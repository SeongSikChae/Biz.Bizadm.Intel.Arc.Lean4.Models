module

public import ArcModel.Tensor

@[expose] public section

namespace ArcModel

/-- An unsigned word type whose bit pattern is written with a fixed number of hexadecimal digits. -/
class HexWord (Word : Type) where
  digits : Nat
  toUInt64 : Word → UInt64
  ofUInt64 : UInt64 → Word

instance : HexWord UInt8 where
  digits := 2
  toUInt64 := UInt8.toUInt64
  ofUInt64 := UInt64.toUInt8

instance : HexWord UInt16 where
  digits := 4
  toUInt64 := UInt16.toUInt64
  ofUInt64 := UInt64.toUInt16

instance : HexWord UInt32 where
  digits := 8
  toUInt64 := UInt32.toUInt64
  ofUInt64 := UInt64.toUInt32

instance : HexWord UInt64 where
  digits := 16
  toUInt64 := id
  ofUInt64 := id

namespace TensorText

def hexDigit (nibble : UInt8) : UInt8 :=
  if nibble < 10 then nibble + 48 else nibble + 87

/-- Appends the lowest `count` hexadecimal digits of `bits`, the most significant one first. -/
def pushHex (bits : UInt64) (bytes : ByteArray) : Nat → ByteArray
  | 0 => bytes
  | count + 1 =>
    pushHex bits (bytes.push (hexDigit ((bits >>> (4 * count).toUInt64) &&& 15).toUInt8)) count

/-- Values above 15 mark a byte that is not a lower-case hexadecimal digit. -/
def digitValue (byte : UInt8) : UInt8 :=
  if 48 ≤ byte && byte ≤ 57 then byte - 48
  else if 97 ≤ byte && byte ≤ 102 then byte - 87
  else 255

def parseHex (bytes : ByteArray) (start : Nat) (value : UInt64) : Nat → Option UInt64
  | 0 => some value
  | count + 1 =>
    let digit := digitValue (bytes.get! start)
    if digit > 15 then none
    else parseHex bytes (start + 1) ((value <<< 4) ||| digit.toUInt64) count

@[specialize]
def parseWords {Word : Type} [HexWord Word] (bytes : ByteArray) (start : Nat)
    (words : Array Word) : Nat → Option (Array Word)
  | 0 => some words
  | count + 1 =>
    match parseHex bytes start 0 (HexWord.digits Word) with
    | none => none
    | some bits =>
      parseWords bytes (start + HexWord.digits Word) (words.push (HexWord.ofUInt64 bits)) count

def parseSize (text : String) : Option Nat :=
  if text.isEmpty || !text.all Char.isDigit then none else text.toNat?

def showShape (shape : Shape) : String :=
  "[" ++ ",".intercalate (shape.map toString) ++ "]"

def parseShape (text : String) : Option Shape :=
  if text == "[]" then some []
  else if text.startsWith "[" && text.endsWith "]" then
    (((text.drop 1).dropEnd 1).toString.splitOn ",").mapM parseSize
  else none

/-- Writes `<bits per word><shape>:<words>`, for example `32[2]:3f80000040000000`. -/
@[specialize]
def showTensor {Word : Type} [HexWord Word] (tensor : Tensor Word) : String :=
  let digits := HexWord.digits Word
  let header := s!"{4 * digits}{showShape tensor.shape}:"
  let bytes := tensor.words.foldl (fun bytes word => pushHex (HexWord.toUInt64 word) bytes digits)
    (ByteArray.emptyWithCapacity (tensor.words.size * digits))
  header ++ String.fromUTF8! bytes

@[specialize]
def parseTensor {Word : Type} [HexWord Word] (text : String) : Option (Tensor Word) :=
  let digits := HexWord.digits Word
  match text.splitOn ":" with
  | [header, body] =>
    let widthText := toString (4 * digits)
    if !header.startsWith widthText then none
    else
      match parseShape (header.drop widthText.length).toString with
      | none => none
      | some shape =>
        let bytes := body.toUTF8
        let count := elementCount shape
        if bytes.size != count * digits then none
        else
          match parseWords bytes 0 (Array.mkEmpty count) count with
          | none => none
          | some words => if h : words.size = elementCount shape then some ⟨shape, words, h⟩ else none
  | _ => none

end TensorText

end ArcModel
