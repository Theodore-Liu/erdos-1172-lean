/-
Copyright 2026 Jingze Liu. Released under the Apache License, Version 2.0
(see the LICENSE file).
-/
module

public import Erdos1172Lean

/-!
# Erdős Problem 1172: proof of the Erdős-Rado instance

Comparator checks that the theorem has the same statement as in `Challenge.lean`.
-/

@[expose] public section

open Cardinal Ordinal

namespace Erdos1172

theorem erdos_rado_binary_instance (hGCH : GCH) :
    OrdinalRamsey (ω_ 2) (ω_ 1 + 1) (ω_ 1 + 1) :=
  ErdosRadoF.erdos_rado_binary_instance' hGCH

end Erdos1172
