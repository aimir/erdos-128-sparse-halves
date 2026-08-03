import Erdos128.C4Certificate.Defs

namespace Erdos128.C4Certificate

/-- One inversion digit in the Lehmer rank. -/
def inversionBit (left right : Fin 6) : Nat :=
  if right < left then 1 else 0

/-- Lexicographic Lehmer rank of a six-label order. -/
def orderLehmerCode (p : Fin 6 -> Fin 6) : Nat :=
  120 * (inversionBit (p 0) (p 1) + inversionBit (p 0) (p 2) +
    inversionBit (p 0) (p 3) + inversionBit (p 0) (p 4) +
    inversionBit (p 0) (p 5)) +
  24 * (inversionBit (p 1) (p 2) + inversionBit (p 1) (p 3) +
    inversionBit (p 1) (p 4) + inversionBit (p 1) (p 5)) +
  6 * (inversionBit (p 2) (p 3) + inversionBit (p 2) (p 4) +
    inversionBit (p 2) (p 5)) +
  2 * (inversionBit (p 3) (p 4) + inversionBit (p 3) (p 5)) +
  inversionBit (p 4) (p 5)

end Erdos128.C4Certificate
