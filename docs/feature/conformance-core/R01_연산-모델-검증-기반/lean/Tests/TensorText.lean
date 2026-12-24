import ArcModel.TensorText

open ArcModel TensorText

def roundTrips {Word : Type} [HexWord Word] [BEq Word] (shape : Shape) (words : Array Word) : Bool :=
  if h : words.size = elementCount shape then
    match (parseTensor (showTensor ⟨shape, words, h⟩) : Option (Tensor Word)) with
    | some back => back.shape == shape && back.words == words
    | none => false
  else false

#guard roundTrips [256] (Array.ofFn (n := 256) fun i => i.val.toUInt8)
#guard roundTrips [256, 256] (Array.ofFn (n := elementCount [256, 256]) fun i => i.val.toUInt16)
#guard roundTrips [32] (Array.ofFn (n := 32) fun i => (1 : UInt32) <<< i.val.toUInt32)
#guard roundTrips [3] #[(0xffffffff : UInt32), 0x01234567, 0x89abcdef]
#guard roundTrips [64] (Array.ofFn (n := 64) fun i => (1 : UInt64) <<< i.val.toUInt64)
#guard roundTrips [2] #[(0xffffffffffffffff : UInt64), 0x0123456789abcdef]
#guard roundTrips [0, 3] (#[] : Array UInt8)
#guard roundTrips [0, 3] (#[] : Array UInt16)
#guard roundTrips [0, 3] (#[] : Array UInt32)
#guard roundTrips [0, 3] (#[] : Array UInt64)
#guard roundTrips [] #[(0xa5 : UInt8)]
#guard roundTrips [] #[(0xa5c3 : UInt16)]
#guard roundTrips [] #[(0x3f800000 : UInt32)]
#guard roundTrips [] #[(0xfedcba9876543210 : UInt64)]

#guard showTensor (⟨[2], #[0x3f800000, 0x40000000], rfl⟩ : Tensor UInt32) == "32[2]:3f80000040000000"
#guard showTensor (⟨[], #[0x3f800000], rfl⟩ : Tensor UInt32) == "32[]:3f800000"
#guard showTensor (⟨[0, 3], #[], rfl⟩ : Tensor UInt32) == "32[0,3]:"
#guard showTensor (⟨[2, 1], #[0x0a, 0xff], rfl⟩ : Tensor UInt8) == "8[2,1]:0aff"
#guard showTensor (⟨[1], #[0x00ab], rfl⟩ : Tensor UInt16) == "16[1]:00ab"
#guard showTensor (⟨[1], #[0x0123456789abcdef], rfl⟩ : Tensor UInt64) == "64[1]:0123456789abcdef"

#guard (["32[1]:3F800000", "32[1]:3f80000", "32[1]:3f8000000", "32[1]:3g800000", "32[1]: 3f800000",
    "32[1] :3f800000", "32[1]:3f800000 ", "32[1]:3f800000\r", " 32[1]:3f800000", "32[1]3f800000",
    "32[1]:3f80:0000", "16[1]:3f800000", "32(1):3f800000", "32[1,]:3f800000", "32[,1]:3f800000",
    "32[ 1]:3f800000", "32[-1]:3f800000", "32[+1]:3f800000", "32[1:3f800000", "32[2]:3f800000",
    "32:3f800000", "[1]:3f800000", ""].all
  fun text => (parseTensor text : Option (Tensor UInt32)).isNone)
#guard (parseTensor "32[1]:3f800000" : Option (Tensor UInt8)).isNone
#guard (parseTensor "8[1]:3f" : Option (Tensor UInt16)).isNone
#guard (parseTensor "16[1]:3f80" : Option (Tensor UInt64)).isNone
