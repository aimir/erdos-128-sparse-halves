import Mathlib.Data.Fintype.Basic

/-!
# Lightweight six-label orders

This tiny module isolates the coordinate-level order constructor from the
large literal certificate data in `C4Certificate.Defs`.  Generated
bijectivity leaves can therefore kernel-check their five permutations without
loading the complete six-vertex certificate environment.
-/

namespace Erdos128.C4Certificate

/-- A lightweight copy of the certificate's six-label order constructor.
It deliberately has a distinct name, so direct checking modules can later be
imported beside the original `C4Certificate.Defs` without duplicate constants. -/
def directOrder6 (a b c d e f : Fin 6) : Fin 6 → Fin 6
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | 4 => e
  | 5 => f

end Erdos128.C4Certificate
