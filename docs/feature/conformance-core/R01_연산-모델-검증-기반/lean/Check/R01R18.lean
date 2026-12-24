import F32Add.AllowedSum
import Oracles.R01R18
import Conformance.Link

#require_relation «R01-R18» F32Add.rel F32Add.model
#require_oracle main «R01-R18»
