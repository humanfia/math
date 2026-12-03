import Submission.Obl.br3_forced_root_gap_rate_improvement.GridGeometry
import Submission.Obl.br3_forced_root_gap_rate_improvement.FiniteMenu

namespace Submission.Obl.br3_forced_root_gap_rate_improvement

open Submission.Lib.BR3PacketCut
open Submission.Lib.BR3PacketAssembly

/-- The alphabet includes all earlier atoms as well as all output sites.
Unused atom cells therefore receive a normal in the same finite predictor. -/
noncomputable def bufferedUnionKey (S : PacketSystem) {T : Type*}
    (cT : T → ℝ) (VT YT : T → E2) (C r u : ℝ) (j : Fin 16) :
    Fin S.m ⊕ T → ℝ × (Fin 4 → ℤ) :=
  Sum.elim (fun O => PacketSystem.bufferedKey S C r u j (S.c O) (S.W O) (S.Y O))
    (fun i => (cT i, complexColumnGrid (transportBufferWidth S.ε C r u) j
      (planeComplex (VT i)) (planeComplex (YT i))))

abbrev BufferedMenu (S : PacketSystem) {T : Type*}
    (cT : T → ℝ) (VT YT : T → E2) (C r u : ℝ) (j : Fin 16) :=
  FiniteMenu (bufferedUnionKey S cT VT YT C r u j)

namespace BufferedMenu

variable {S : PacketSystem} {T : Type*} {cT : T → ℝ} {VT YT : T → E2}
  {C r u : ℝ} {j : Fin 16} (M : BufferedMenu S cT VT YT C r u j)

noncomputable def output (O : Fin S.m) : Fin M.count := M.index (Sum.inl O)
noncomputable def source (i : T) : Fin M.count := M.index (Sum.inr i)
noncomputable def time (p : Fin M.count) : ℝ := (M.decode p).1
noncomputable def bins (p : Fin M.count) : Fin 4 → ℤ := (M.decode p).2

theorem output_decode (O : Fin S.m) : M.decode (M.output O) =
    PacketSystem.bufferedKey S C r u j (S.c O) (S.W O) (S.Y O) := M.decode_index _

theorem source_decode (i : T) : M.decode (M.source i) =
    (cT i, complexColumnGrid (transportBufferWidth S.ε C r u) j
      (planeComplex (VT i)) (planeComplex (YT i))) := M.decode_index _

theorem key_injective : Function.Injective (fun p => (M.time p, M.bins p)) := M.decode_injective

theorem output_time (O : Fin S.m) : M.time (M.output O) =
    PacketSystem.earlierCenter S r (S.c O) := congrArg Prod.fst (M.output_decode O)

theorem output_bins (O : Fin S.m) : M.bins (M.output O) =
    complexColumnGrid (transportBufferWidth S.ε C r u) j (planeComplex (S.W O))
      (planeComplex (PacketSystem.earlierPosition S r (S.c O) (S.W O) (S.Y O))) :=
  congrArg Prod.snd (M.output_decode O)

/-- Actual aperture compatibility recovers the complete earlier time
component of the buffered coarse key. -/
theorem time_of_compatible {D : Aperture} {O : Fin S.m}
    (he : 0 < S.ε) (he1 : S.ε < 1) (hrt : r ≤ S.t) (hc : S.Compat O D) :
    M.time (M.output O) = TimeBoxes.center (TimeBoxes.exponent S.ε r)
      (D.k / (2 : ℤ) ^ (S.nt - TimeBoxes.exponent S.ε r)) := by
  rw [M.output_time, PacketSystem.earlierCenter_recovered he he1 hrt, hc.1]

/-- The simultaneous physical buffer gives equal source and output labels
on every possible contributing edge; it never chooses a source in advance. -/
theorem source_eq_output {ω : Fin S.m} {i : T}
    (hkey : (cT i, complexColumnGrid (transportBufferWidth S.ε C r u) j
        (planeComplex (VT i)) (planeComplex (YT i))) =
      PacketSystem.bufferedKey S C r u j (S.c ω) (S.W ω) (S.Y ω)) :
    M.source i = M.output ω :=
  M.decode_injective ((M.source_decode i).trans (hkey.trans (M.output_decode ω).symm))

end BufferedMenu

end Submission.Obl.br3_forced_root_gap_rate_improvement
