import Submission.GeckAdjoint
import Submission.CasimirSpectral
import Submission.EnvelopingModule
import Submission.TensorCasimir
import Submission.TensorLie

namespace Submission.GeckAdjointTensor

open scoped TensorProduct
open Submission.GeckAdjoint Submission.TensorCasimir Submission.TensorLie
open Submission.CasimirSpectral

noncomputable section

local instance : LieRingModule (LieAlgebra.e₈ ℂ) GeckLie := lieRingModule
local instance : LieModule ℂ (LieAlgebra.e₈ ℂ) GeckLie := lieModule

abbrev Symmetric : Submodule ℂ (GeckLie ⊗[ℂ] GeckLie) :=
  symmetricSubmodule ℂ (LieAlgebra.e₈ ℂ) GeckLie

abbrev Alternating : Submodule ℂ (GeckLie ⊗[ℂ] GeckLie) :=
  alternatingSubmodule ℂ (LieAlgebra.e₈ ℂ) GeckLie

theorem finrank_add : Module.finrank ℂ Symmetric + Module.finrank ℂ Alternating = 61504 := by
  have hpq : IsCompl
      (symmetricSubmodule ℂ (LieAlgebra.e₈ ℂ) GeckLie)
      (alternatingSubmodule ℂ (LieAlgebra.e₈ ℂ) GeckLie) :=
    isCompl_symmetric_alternating_complex
  have hpq' : IsCompl Symmetric Alternating :=
    LieSubmodule.isCompl_toSubmodule.mpr hpq
  calc
    Module.finrank ℂ Symmetric + Module.finrank ℂ Alternating =
        Module.finrank ℂ (GeckLie ⊗[ℂ] GeckLie) := by
      simpa only using Submodule.finrank_add_eq_of_isCompl hpq'
    _ = 61504 := by rw [Module.finrank_tensorProduct, geckLie_finrank]

theorem finrank_sub_cast :
    (Module.finrank ℂ Symmetric : ℂ) - Module.finrank ℂ Alternating = 248 := by
  calc
    (Module.finrank ℂ Symmetric : ℂ) - Module.finrank ℂ Alternating =
        LinearMap.trace ℂ (GeckLie ⊗[ℂ] GeckLie)
          (comm (R := ℂ) (L := LieAlgebra.e₈ ℂ)
            (M := GeckLie) (N := GeckLie)).toLinearMap :=
      trace_comm_eq_finrank_sub.symm
    _ = Module.finrank ℂ GeckLie := by
      change LinearMap.trace ℂ (GeckLie ⊗[ℂ] GeckLie)
        (TensorProduct.comm ℂ GeckLie GeckLie).toLinearMap = _
      exact trace_comm
    _ = 248 := by exact_mod_cast geckLie_finrank

theorem symmetric_finrank : Module.finrank ℂ Symmetric = 30876 := by
  have hsum := finrank_add
  have hdiff : (Module.finrank ℂ Symmetric : ℤ) - Module.finrank ℂ Alternating = 248 := by
    exact_mod_cast finrank_sub_cast
  omega

theorem alternating_finrank : Module.finrank ℂ Alternating = 30628 := by
  have hsum := finrank_add
  have hdiff : (Module.finrank ℂ Symmetric : ℤ) - Module.finrank ℂ Alternating = 248 := by
    exact_mod_cast finrank_sub_cast
  omega

theorem bracketLinear_comm (t : GeckLie ⊗[ℂ] GeckLie) :
    bracketLinear (comm (L := LieAlgebra.e₈ ℂ) t) = -bracketLinear t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [comm_tmul, bracketLinear_tmul]
    exact (lie_skew y x).symm
  | add x y hx hy =>
    rw [map_add, map_add, hx, hy, map_add, neg_add]

abbrev AlternatingLie := alternatingSubmodule ℂ (LieAlgebra.e₈ ℂ) GeckLie

noncomputable def alternatingBracket : AlternatingLie →ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ GeckLie :=
  bracketLieModuleHom.comp AlternatingLie.incl

theorem alternatingBracket_surjective : Function.Surjective alternatingBracket := by
  intro y
  obtain ⟨t, rfl⟩ := bracketLinear_surjective y
  let a := (2 : ℂ)⁻¹ • (t - comm (L := LieAlgebra.e₈ ℂ) t)
  have ha : a ∈ AlternatingLie := by
    rw [mem_alternatingSubmodule_iff]
    simp only [a, map_smul, map_sub, comm_comm]
    module
  refine ⟨⟨a, ha⟩, ?_⟩
  change bracketLinear a = bracketLinear t
  simp only [a, map_smul, map_sub, bracketLinear_comm]
  module

set_option maxHeartbeats 0 in
theorem alternatingBracket_ker_finrank :
    Module.finrank ℂ alternatingBracket.toLinearMap.ker = 30380 := by
  have hrange : alternatingBracket.toLinearMap.range = ⊤ :=
    LinearMap.range_eq_top.mpr alternatingBracket_surjective
  have h := LinearMap.finrank_range_add_finrank_ker alternatingBracket.toLinearMap
  rw [hrange, finrank_top, geckLie_finrank] at h
  have hdomain : Module.finrank ℂ AlternatingLie = 30628 := by
    exact alternating_finrank
  rw [hdomain] at h
  omega

noncomputable def killingLinear : (GeckLie ⊗[ℂ] GeckLie) →ₗ[ℂ] ℂ :=
  TensorProduct.lift (killingForm ℂ GeckLie)

@[simp]
theorem killingLinear_tmul (x y : GeckLie) :
    killingLinear (x ⊗ₜ[ℂ] y) = killingForm ℂ GeckLie x y := by
  simp [killingLinear]

theorem killingLinear_comm (t : GeckLie ⊗[ℂ] GeckLie) :
    killingLinear (comm (L := LieAlgebra.e₈ ℂ) t) = killingLinear t := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    simp only [comm_tmul, killingLinear_tmul]
    simpa [killingForm] using
      (LieModule.traceForm_isSymm ℂ GeckLie GeckLie).eq x y |>.symm
  | add x y hx hy => rw [map_add, map_add, hx, hy, map_add]

theorem killingLinear_lie_geck (z : GeckLie) (t : GeckLie ⊗[ℂ] GeckLie) :
    killingLinear ⁅z, t⁆ = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add]
    simp only [killingLinear_tmul]
    have h := LieModule.traceForm_lieInvariant ℂ GeckLie GeckLie z x y
    rw [h]
    exact neg_add_cancel _
  | add x y hx hy =>
    rw [lie_add, map_add, hx, hy, add_zero]

theorem killingLinear_lie (z : LieAlgebra.e₈ ℂ) (t : GeckLie ⊗[ℂ] GeckLie) :
    killingLinear ⁅z, t⁆ = 0 := by
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul x y =>
    rw [TensorProduct.LieModule.lie_tmul_right, map_add]
    simp only [killingLinear_tmul]
    have h := LieModule.traceForm_lieInvariant ℂ GeckLie GeckLie
      (certificate.toLieHom z) x y
    change killingForm ℂ GeckLie ⁅certificate.toLieHom z, x⁆ y +
      killingForm ℂ GeckLie x ⁅certificate.toLieHom z, y⁆ = 0
    rw [h]
    exact neg_add_cancel _
  | add x y hx hy =>
    rw [lie_add, map_add, hx, hy, add_zero]

abbrev SymmetricLie := symmetricSubmodule ℂ (LieAlgebra.e₈ ℂ) GeckLie

noncomputable def symmetricKilling : SymmetricLie →ₗ[ℂ] ℂ :=
  killingLinear.comp (SymmetricLie : Submodule ℂ (GeckLie ⊗[ℂ] GeckLie)).subtype

set_option maxHeartbeats 0 in
theorem symmetricKilling_surjective : Function.Surjective symmetricKilling := by
  haveI : Nontrivial GeckLie := Module.nontrivial_of_finrank_pos (by
    rw [geckLie_finrank]
    norm_num)
  obtain ⟨x, hx⟩ := exists_ne (0 : GeckLie)
  have hBx : killingForm ℂ GeckLie x ≠ 0 := by
    intro h
    have hxker : x ∈ LinearMap.ker (killingForm ℂ GeckLie) := h
    rw [LieAlgebra.IsKilling.ker_killingForm_eq_bot] at hxker
    exact hx (by simpa using hxker)
  obtain ⟨y, hxy⟩ : ∃ y, killingForm ℂ GeckLie x y ≠ 0 := by
    by_contra h
    push Not at h
    apply hBx
    ext y
    exact h y
  let t := x ⊗ₜ[ℂ] y
  let s := (2 : ℂ)⁻¹ • (t + comm (L := LieAlgebra.e₈ ℂ) t)
  have hs : s ∈ SymmetricLie := by
    rw [mem_symmetricSubmodule_iff]
    simp only [s, map_smul, map_add, comm_comm]
    module
  have hKs : symmetricKilling ⟨s, hs⟩ = killingForm ℂ GeckLie x y := by
    change killingLinear s = _
    simp only [s, map_smul, map_add, killingLinear_comm, t, killingLinear_tmul]
    module
  intro c
  refine ⟨(killingForm ℂ GeckLie x y)⁻¹ • c • ⟨s, hs⟩, ?_⟩
  rw [map_smul, map_smul, hKs]
  simp only [smul_eq_mul]
  field_simp

set_option maxHeartbeats 0 in
theorem symmetricKilling_ker_finrank :
    Module.finrank ℂ symmetricKilling.ker = 30875 := by
  have hrange : symmetricKilling.range = ⊤ :=
    LinearMap.range_eq_top.mpr symmetricKilling_surjective
  have h := LinearMap.finrank_range_add_finrank_ker symmetricKilling
  rw [hrange, finrank_top, Module.finrank_self] at h
  have hdomain : Module.finrank ℂ SymmetricLie = 30876 := by
    exact symmetric_finrank
  rw [hdomain] at h
  omega

noncomputable def symmetricKillingKernel :
    LieSubmodule ℂ (LieAlgebra.e₈ ℂ) SymmetricLie where
  __ := symmetricKilling.ker
  lie_mem := by
    intro z t _
    change symmetricKilling ⁅z, t⁆ = 0
    change killingLinear ⁅z, (t : GeckLie ⊗[ℂ] GeckLie)⁆ = 0
    exact killingLinear_lie z t

theorem killingNondegenerate :
    (killingForm ℂ GeckLie).Nondegenerate :=
  LieAlgebra.IsKilling.killingForm_nondegenerate ℂ GeckLie

theorem killingSymm : (killingForm ℂ GeckLie).IsSymm := by
  constructor
  intro x y
  simpa [killingForm] using
    (LieModule.traceForm_isSymm ℂ GeckLie GeckLie).eq x y

theorem killingInvariant : (killingForm ℂ GeckLie).lieInvariant GeckLie :=
  LieModule.traceForm_lieInvariant ℂ GeckLie GeckLie

noncomputable def bracketGeckHom :
    (GeckLie ⊗[ℂ] GeckLie) →ₗ⁅ℂ,GeckLie⁆ GeckLie where
  toLinearMap := bracketLinear
  map_lie' := by
    intro z t
    induction t using TensorProduct.induction_on with
    | zero => simp
    | tmul x y =>
      rw [TensorProduct.LieModule.lie_tmul_right]
      change bracketLinear (⁅z, x⁆ ⊗ₜ[ℂ] y + x ⊗ₜ[ℂ] ⁅z, y⁆) =
        ⁅z, bracketLinear (x ⊗ₜ[ℂ] y)⁆
      rw [map_add, bracketLinear_tmul, bracketLinear_tmul, bracketLinear_tmul]
      exact (leibniz_lie z x y).symm
    | add x y hx hy =>
      change bracketLinear ⁅z, x⁆ = ⁅z, bracketLinear x⁆ at hx
      change bracketLinear ⁅z, y⁆ = ⁅z, bracketLinear y⁆ at hy
      change bracketLinear ⁅z, x + y⁆ = ⁅z, bracketLinear (x + y)⁆
      rw [lie_add, map_add, hx, hy, map_add, lie_add]

noncomputable def killingGeckHom :
    (GeckLie ⊗[ℂ] GeckLie) →ₗ⁅ℂ,GeckLie⁆ TrivialLieModule ℂ GeckLie ℂ where
  toLinearMap := killingLinear
  map_lie' := by
    intro z t
    change killingLinear ⁅z, t⁆ = 0
    exact killingLinear_lie_geck z t

/-- The tensor Casimir interaction, normalized so that the adjoint Casimir
eigenvalue is `60`. -/
noncomputable def casimirInteraction :
    Module.End ℂ (GeckLie ⊗[ℂ] GeckLie) :=
  (60 : ℂ) • interaction (M := GeckLie) (N := GeckLie)
    (killingForm ℂ GeckLie) killingNondegenerate

theorem casimirInteraction_comm (t : GeckLie ⊗[ℂ] GeckLie) :
    casimirInteraction (TensorProduct.comm ℂ GeckLie GeckLie t) =
      TensorProduct.comm ℂ GeckLie GeckLie (casimirInteraction t) := by
  change (60 : ℂ) • interaction (M := GeckLie) (N := GeckLie)
      (killingForm ℂ GeckLie) killingNondegenerate
        (TensorProduct.comm ℂ GeckLie GeckLie t) =
    TensorProduct.comm ℂ GeckLie GeckLie
      ((60 : ℂ) • interaction (M := GeckLie) (N := GeckLie)
        (killingForm ℂ GeckLie) killingNondegenerate t)
  rw [map_smul]
  congr 1
  exact interaction_comm (M := GeckLie) (killingForm ℂ GeckLie)
    killingNondegenerate killingSymm t

theorem casimirInteraction_lie (z : LieAlgebra.e₈ ℂ)
    (t : GeckLie ⊗[ℂ] GeckLie) :
    casimirInteraction ⁅z, t⁆ = ⁅z, casimirInteraction t⁆ := by
  change (60 : ℂ) • interaction (M := GeckLie) (N := GeckLie)
      (killingForm ℂ GeckLie) killingNondegenerate
        ⁅certificate.toLieHom z, t⁆ =
    ⁅certificate.toLieHom z,
      (60 : ℂ) • interaction (M := GeckLie) (N := GeckLie)
        (killingForm ℂ GeckLie) killingNondegenerate t⁆
  rw [lie_smul]
  congr 1
  exact interaction_lie (M := GeckLie) (N := GeckLie)
    (killingForm ℂ GeckLie) killingNondegenerate killingSymm killingInvariant
    (certificate.toLieHom z) t

theorem bracketLinear_casimirInteraction (t : GeckLie ⊗[ℂ] GeckLie) :
    bracketLinear (casimirInteraction t) = (-30 : ℂ) • bracketLinear t := by
  let B := killingForm ℂ GeckLie
  let hB := killingNondegenerate
  let Ω := interaction (M := GeckLie) (N := GeckLie) B hB
  have hnat := map_casimir B hB bracketGeckHom t
  have htensor := killing_casimir_tensor_adjoint (K := ℂ) (L := GeckLie) t
  have hadj := LinearMap.congr_fun
    (killing_casimir_adjoint (K := ℂ) (L := GeckLie)) (bracketLinear t)
  change bracketLinear (casimir (M := GeckLie ⊗[ℂ] GeckLie) B hB t) =
    casimir (M := GeckLie) B hB (bracketLinear t) at hnat
  change casimir (M := GeckLie ⊗[ℂ] GeckLie) B hB t =
    (2 : ℂ) • t + (2 : ℂ) • Ω t at htensor
  change casimir (M := GeckLie) B hB (bracketLinear t) = bracketLinear t at hadj
  rw [htensor, hadj, map_add, map_smul, map_smul] at hnat
  change bracketLinear ((60 : ℂ) • Ω t) = (-30 : ℂ) • bracketLinear t
  rw [map_smul]
  have htwo : (2 : ℂ) • bracketLinear (Ω t) = -bracketLinear t := by
    calc
      (2 : ℂ) • bracketLinear (Ω t) =
          ((2 : ℂ) • bracketLinear t + (2 : ℂ) • bracketLinear (Ω t)) -
            (2 : ℂ) • bracketLinear t := by module
      _ = bracketLinear t - (2 : ℂ) • bracketLinear t := by rw [hnat]
      _ = -bracketLinear t := by module
  calc
    (60 : ℂ) • bracketLinear (Ω t) =
        (30 : ℂ) • ((2 : ℂ) • bracketLinear (Ω t)) := by module
    _ = (30 : ℂ) • (-bracketLinear t) := congrArg (fun z => (30 : ℂ) • z) htwo
    _ = (-30 : ℂ) • bracketLinear t := by module

theorem killingLinear_casimirInteraction (t : GeckLie ⊗[ℂ] GeckLie) :
    killingLinear (casimirInteraction t) = (-60 : ℂ) * killingLinear t := by
  let B := killingForm ℂ GeckLie
  let hB := killingNondegenerate
  let Ω := interaction (M := GeckLie) (N := GeckLie) B hB
  have hnat := map_casimir B hB killingGeckHom t
  have htensor := killing_casimir_tensor_adjoint (K := ℂ) (L := GeckLie) t
  have htriv : casimir (M := TrivialLieModule ℂ GeckLie ℂ) B hB (killingGeckHom t) = 0 := by
    simp only [casimir_apply, trivial_lie_zero, Finset.sum_const_zero]
  change killingLinear (casimir (M := GeckLie ⊗[ℂ] GeckLie) B hB t) =
    casimir (M := TrivialLieModule ℂ GeckLie ℂ) B hB (killingGeckHom t) at hnat
  change casimir (M := GeckLie ⊗[ℂ] GeckLie) B hB t =
    (2 : ℂ) • t + (2 : ℂ) • Ω t at htensor
  rw [htriv, htensor, map_add, map_smul, map_smul] at hnat
  change killingLinear ((60 : ℂ) • Ω t) = (-60 : ℂ) * killingLinear t
  rw [map_smul]
  simp only [smul_eq_mul]
  change (2 : ℂ) * killingLinear t + (2 : ℂ) * killingLinear (Ω t) = 0 at hnat
  have htwo : (2 : ℂ) * killingLinear (Ω t) = -(2 : ℂ) * killingLinear t := by
    calc
      (2 : ℂ) * killingLinear (Ω t) =
          ((2 : ℂ) * killingLinear t + (2 : ℂ) * killingLinear (Ω t)) -
            (2 : ℂ) * killingLinear t := by ring
      _ = 0 - (2 : ℂ) * killingLinear t := by rw [hnat]
      _ = -(2 : ℂ) * killingLinear t := by ring
  calc
    (60 : ℂ) * killingLinear (Ω t) =
        (30 : ℂ) * ((2 : ℂ) * killingLinear (Ω t)) := by ring
    _ = (30 : ℂ) * (-(2 : ℂ) * killingLinear t) := by rw [htwo]
    _ = (-60 : ℂ) * killingLinear t := by ring

theorem casimirInteraction_mem_symmetric {t : GeckLie ⊗[ℂ] GeckLie}
    (ht : t ∈ SymmetricLie) : casimirInteraction t ∈ SymmetricLie := by
  rw [mem_symmetricSubmodule_iff] at ht ⊢
  calc
    comm (L := LieAlgebra.e₈ ℂ) (casimirInteraction t) =
        casimirInteraction (comm (L := LieAlgebra.e₈ ℂ) t) :=
      (casimirInteraction_comm t).symm
    _ = casimirInteraction t := congrArg casimirInteraction ht

theorem casimirInteraction_mem_alternating {t : GeckLie ⊗[ℂ] GeckLie}
    (ht : t ∈ AlternatingLie) : casimirInteraction t ∈ AlternatingLie := by
  rw [mem_alternatingSubmodule_iff] at ht ⊢
  calc
    comm (L := LieAlgebra.e₈ ℂ) (casimirInteraction t) =
        casimirInteraction (comm (L := LieAlgebra.e₈ ℂ) t) :=
      (casimirInteraction_comm t).symm
    _ = casimirInteraction (-t) := congrArg casimirInteraction ht
    _ = -casimirInteraction t := map_neg casimirInteraction t

noncomputable def symmetricCasimir :
    SymmetricLie →ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ SymmetricLie where
  toFun t := ⟨casimirInteraction t, casimirInteraction_mem_symmetric t.property⟩
  map_add' x y := Subtype.ext (map_add casimirInteraction
    (x : GeckLie ⊗[ℂ] GeckLie) (y : GeckLie ⊗[ℂ] GeckLie))
  map_smul' r x := Subtype.ext (map_smul casimirInteraction r
    (x : GeckLie ⊗[ℂ] GeckLie))
  map_lie' := by
    intro z t
    apply Subtype.ext
    exact casimirInteraction_lie z (t : GeckLie ⊗[ℂ] GeckLie)

noncomputable def alternatingCasimir :
    AlternatingLie →ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ AlternatingLie where
  toFun t := ⟨casimirInteraction t, casimirInteraction_mem_alternating t.property⟩
  map_add' x y := Subtype.ext (map_add casimirInteraction
    (x : GeckLie ⊗[ℂ] GeckLie) (y : GeckLie ⊗[ℂ] GeckLie))
  map_smul' r x := Subtype.ext (map_smul casimirInteraction r
    (x : GeckLie ⊗[ℂ] GeckLie))
  map_lie' := by
    intro z t
    apply Subtype.ext
    exact casimirInteraction_lie z (t : GeckLie ⊗[ℂ] GeckLie)

noncomputable def geckCoBracket : GeckLie →ₗ[ℂ] GeckLie ⊗[ℂ] GeckLie :=
  coBracket (killingForm ℂ GeckLie) killingNondegenerate

theorem geckCoBracket_mem_alternating (x : GeckLie) :
    geckCoBracket x ∈ AlternatingLie := by
  rw [mem_alternatingSubmodule_iff]
  exact coBracket_comm (killingForm ℂ GeckLie) killingNondegenerate
    killingSymm killingInvariant x

noncomputable def alternatingCoBracket :
    GeckLie →ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ AlternatingLie where
  toFun x := ⟨geckCoBracket x, geckCoBracket_mem_alternating x⟩
  map_add' x y := Subtype.ext (map_add geckCoBracket x y)
  map_smul' r x := Subtype.ext (map_smul geckCoBracket r x)
  map_lie' := by
    intro z x
    apply Subtype.ext
    change coBracket (killingForm ℂ GeckLie) killingNondegenerate
        ⁅certificate.toLieHom z, x⁆ =
      ⁅certificate.toLieHom z,
        coBracket (killingForm ℂ GeckLie) killingNondegenerate x⁆
    exact coBracket_lie (killingForm ℂ GeckLie) killingNondegenerate
      killingSymm killingInvariant (certificate.toLieHom z) x

@[simp]
theorem alternatingBracket_coBracket (x : GeckLie) :
    alternatingBracket (alternatingCoBracket x) = x := by
  change bracketLinear (geckCoBracket x) = x
  rw [show bracketLinear = tensorBracket (K := ℂ) (L := GeckLie) by rfl]
  change tensorBracket (coBracket (killingForm ℂ GeckLie) killingNondegenerate x) = x
  rw [tensorBracket_coBracket]
  exact LinearMap.congr_fun
    (killing_casimir_adjoint (K := ℂ) (L := GeckLie)) x

theorem alternatingCoBracket_injective : Function.Injective alternatingCoBracket := by
  intro x y h
  have := congrArg alternatingBracket h
  simpa using this

noncomputable def alternatingAdjoint :
    LieSubmodule ℂ (LieAlgebra.e₈ ℂ) AlternatingLie :=
  alternatingCoBracket.range

theorem alternatingAdjoint_finrank : Module.finrank ℂ alternatingAdjoint = 248 := by
  change Module.finrank ℂ alternatingCoBracket.toLinearMap.range = 248
  rw [LinearMap.finrank_range_of_inj alternatingCoBracket_injective]
  exact geckLie_finrank

set_option maxHeartbeats 0 in
noncomputable def alternatingAdjointEquiv :
    GeckLie ≃ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ alternatingAdjoint where
  toLieModuleHom := LieModuleHom.codRestrict alternatingAdjoint alternatingCoBracket
    (fun x ↦ show alternatingCoBracket x ∈ alternatingAdjoint from ⟨x, rfl⟩)
  invFun t := alternatingBracket t
  left_inv := alternatingBracket_coBracket
  right_inv := by
    intro t
    rcases t.property with ⟨x, hx⟩
    apply Subtype.ext
    have hxt : x = alternatingBracket t := by
      calc
        x = alternatingBracket (alternatingCoBracket x) :=
          (alternatingBracket_coBracket x).symm
        _ = alternatingBracket t := congrArg alternatingBracket hx
    change alternatingCoBracket (alternatingBracket t) = (t : AlternatingLie)
    calc
      alternatingCoBracket (alternatingBracket t) = alternatingCoBracket x :=
        congrArg alternatingCoBracket hxt.symm
      _ = t := hx

theorem alternatingAdjoint_isIrreducible :
    LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) alternatingAdjoint := by
  exact Submission.EnvelopingModule.LieModuleEquiv.isIrreducible_iff
    alternatingAdjointEquiv |>.mp isIrreducible

set_option maxHeartbeats 0 in
theorem isCompl_alternatingAdjoint_ker :
    IsCompl alternatingAdjoint alternatingBracket.ker := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply le_antisymm
    · intro t ht
      rcases ht.1 with ⟨x, hx⟩
      have hzero : alternatingBracket t = 0 := ht.2
      have hxzero : x = 0 := by
        calc
          x = alternatingBracket (alternatingCoBracket x) :=
            (alternatingBracket_coBracket x).symm
          _ = alternatingBracket t := congrArg alternatingBracket hx
          _ = 0 := hzero
      have htzero : t = 0 := by
        rw [← hx]
        rw [hxzero, map_zero]
      simp [htzero]
    · exact bot_le
  · apply top_unique
    intro t _
    rw [LieSubmodule.mem_sup]
    let a := alternatingCoBracket (alternatingBracket t)
    let k := t - a
    have ha : a ∈ alternatingAdjoint := by
      exact ⟨alternatingBracket t, rfl⟩
    have hk : k ∈ alternatingBracket.ker := by
      change alternatingBracket k = 0
      dsimp only [k, a]
      rw [map_sub, alternatingBracket_coBracket, sub_self]
    exact ⟨a, ha, k, hk, by dsimp only [k]; abel⟩

theorem alternatingCasimir_coBracket (x : GeckLie) :
    alternatingCasimir (alternatingCoBracket x) =
      (-30 : ℂ) • alternatingCoBracket x := by
  apply Subtype.ext
  let B := killingForm ℂ GeckLie
  let hB := killingNondegenerate
  let Ω := interaction (M := GeckLie) (N := GeckLie) B hB
  have hnat := map_casimir B hB
    (coBracketHom B hB killingSymm killingInvariant) x
  have htensor := killing_casimir_tensor_adjoint (K := ℂ) (L := GeckLie) (geckCoBracket x)
  have hadj := LinearMap.congr_fun
    (killing_casimir_adjoint (K := ℂ) (L := GeckLie)) x
  change geckCoBracket (casimir (M := GeckLie) B hB x) =
    casimir (M := GeckLie ⊗[ℂ] GeckLie) B hB (geckCoBracket x) at hnat
  change casimir (M := GeckLie ⊗[ℂ] GeckLie) B hB (geckCoBracket x) =
    (2 : ℂ) • geckCoBracket x + (2 : ℂ) • Ω (geckCoBracket x) at htensor
  change casimir (M := GeckLie) B hB x = x at hadj
  rw [hadj, htensor] at hnat
  change (60 : ℂ) • Ω (geckCoBracket x) =
    (-30 : ℂ) • geckCoBracket x
  have htwo : (2 : ℂ) • Ω (geckCoBracket x) = -geckCoBracket x := by
    calc
      (2 : ℂ) • Ω (geckCoBracket x) =
          ((2 : ℂ) • geckCoBracket x + (2 : ℂ) • Ω (geckCoBracket x)) -
            (2 : ℂ) • geckCoBracket x := by module
      _ = geckCoBracket x - (2 : ℂ) • geckCoBracket x := by rw [← hnat]
      _ = -geckCoBracket x := by module
  calc
    (60 : ℂ) • Ω (geckCoBracket x) =
        (30 : ℂ) • ((2 : ℂ) • Ω (geckCoBracket x)) := by module
    _ = (30 : ℂ) • (-geckCoBracket x) := congrArg (fun z => (30 : ℂ) • z) htwo
    _ = (-30 : ℂ) • geckCoBracket x := by module

/-- On the alternating adjoint square, the Casimir interaction is the projector
onto the adjoint summand, scaled by `-30`. -/
theorem alternatingCasimir_eq_coBracket_bracket (t : AlternatingLie) :
    alternatingCasimir t =
      (-30 : ℂ) • alternatingCoBracket (alternatingBracket t) := by
  apply Subtype.ext
  let B := killingForm ℂ GeckLie
  let hB := killingNondegenerate
  let Omega := interaction (M := GeckLie) (N := GeckLie) B hB
  have h := coBracket_tensorBracket B hB killingSymm killingInvariant
    (t : GeckLie ⊗[ℂ] GeckLie)
  change geckCoBracket (bracketLinear (t : GeckLie ⊗[ℂ] GeckLie)) =
    Omega (TensorProduct.comm ℂ GeckLie GeckLie t) - Omega t at h
  have ht' := (mem_alternatingSubmodule_iff (R := ℂ)
    (L := LieAlgebra.e₈ ℂ) (M := GeckLie) t).mp t.property
  have ht : TensorProduct.comm ℂ GeckLie GeckLie
      (t : GeckLie ⊗[ℂ] GeckLie) = -t := by
    exact ht'
  rw [ht, map_neg] at h
  change (60 : ℂ) • Omega t =
    (-30 : ℂ) • geckCoBracket (bracketLinear (t : GeckLie ⊗[ℂ] GeckLie))
  rw [h]
  module

set_option maxHeartbeats 0 in
theorem alternatingCasimir_eq_zero_of_mem_ker
    (t : AlternatingLie) (ht : t ∈ alternatingBracket.ker) :
    alternatingCasimir t = 0 := by
  rw [alternatingCasimir_eq_coBracket_bracket t]
  change alternatingBracket t = 0 at ht
  rw [ht, map_zero, smul_zero]

abbrev AlternatingZeroEigenspace :
    LieSubmodule ℂ (LieAlgebra.e₈ ℂ) AlternatingLie :=
  lieEigenspace alternatingCasimir 0

abbrev AlternatingAdjointEigenspace :
    LieSubmodule ℂ (LieAlgebra.e₈ ℂ) AlternatingLie :=
  lieEigenspace alternatingCasimir (-30)

set_option maxHeartbeats 0 in
theorem alternatingBracket_ker_eq_zero_eigenspace :
    alternatingBracket.ker = AlternatingZeroEigenspace := by
  ext t
  constructor
  · intro ht
    rw [mem_lieEigenspace_iff]
    rw [alternatingCasimir_eq_zero_of_mem_ker t ht, zero_smul]
  · intro ht
    rw [mem_lieEigenspace_iff] at ht
    simp only [zero_smul] at ht
    have hproj := alternatingCasimir_eq_coBracket_bracket t
    rw [ht] at hproj
    have hc : alternatingCoBracket (alternatingBracket t) = 0 := by
      have hs : (-30 : ℂ) • alternatingCoBracket (alternatingBracket t) = 0 := hproj.symm
      exact (smul_eq_zero.mp hs).resolve_left (by norm_num)
    change alternatingBracket t = 0
    apply alternatingCoBracket_injective
    simpa using hc

set_option maxHeartbeats 0 in
theorem alternatingAdjoint_eq_neg30_eigenspace :
    alternatingAdjoint = AlternatingAdjointEigenspace := by
  ext t
  constructor
  · rintro ⟨x, rfl⟩
    rw [mem_lieEigenspace_iff]
    exact alternatingCasimir_coBracket x
  · intro ht
    rw [mem_lieEigenspace_iff] at ht
    have hproj := alternatingCasimir_eq_coBracket_bracket t
    have hscaled :
        (-30 : ℂ) • alternatingCoBracket (alternatingBracket t) =
          (-30 : ℂ) • t := hproj.symm.trans ht
    have hzero :
        (-30 : ℂ) • (alternatingCoBracket (alternatingBracket t) - t) = 0 := by
      rw [smul_sub, hscaled, sub_self]
    have heq : alternatingCoBracket (alternatingBracket t) = t :=
      sub_eq_zero.mp ((smul_eq_zero.mp hzero).resolve_left (by norm_num))
    exact ⟨alternatingBracket t, heq⟩

set_option maxHeartbeats 0 in
theorem alternatingCasimir_sq (t : AlternatingLie) :
    alternatingCasimir (alternatingCasimir t) =
      (-30 : ℂ) • alternatingCasimir t := by
  have hproj := alternatingCasimir_eq_coBracket_bracket t
  calc
    alternatingCasimir (alternatingCasimir t) =
        alternatingCasimir
          ((-30 : ℂ) • alternatingCoBracket (alternatingBracket t)) :=
      congrArg alternatingCasimir hproj
    _ = (-30 : ℂ) • alternatingCasimir
        (alternatingCoBracket (alternatingBracket t)) := by rw [map_smul]
    _ = (-30 : ℂ) • ((-30 : ℂ) •
        alternatingCoBracket (alternatingBracket t)) := by
      rw [alternatingCasimir_coBracket]
    _ = (-30 : ℂ) • alternatingCasimir t := by rw [hproj]

theorem trace_ad_eq_zero (x : GeckLie) :
    LinearMap.trace ℂ GeckLie (LieAlgebra.ad ℂ GeckLie x) = 0 := by
  obtain ⟨t, rfl⟩ := bracketLinear_surjective x
  induction t using TensorProduct.induction_on with
  | zero => simp
  | tmul u v =>
    rw [bracketLinear_tmul]
    simpa only [LieHom.map_lie] using
      LinearMap.trace_lie (LieAlgebra.ad ℂ GeckLie u)
        (LieAlgebra.ad ℂ GeckLie v)
  | add u v hu hv =>
    rw [map_add]
    simp only [map_add, hu, hv, add_zero]

theorem trace_casimirInteraction :
    LinearMap.trace ℂ (GeckLie ⊗[ℂ] GeckLie) casimirInteraction = 0 := by
  rw [casimirInteraction, map_smul]
  rw [trace_interaction_eq_zero (M := GeckLie) (N := GeckLie)
    (killingForm ℂ GeckLie) killingNondegenerate]
  · simp
  · intro x
    exact trace_ad_eq_zero x

set_option maxHeartbeats 0 in
theorem trace_alternatingCasimir :
    LinearMap.trace ℂ AlternatingLie alternatingCasimir.toLinearMap = -7440 := by
  let T : Module.End ℂ AlternatingLie := alternatingCasimir.toLinearMap
  have hcomp : IsCompl
      (Module.End.eigenspace T (-30)) (Module.End.eigenspace T 0) := by
    change IsCompl (AlternatingAdjointEigenspace : Submodule ℂ AlternatingLie)
      (AlternatingZeroEigenspace : Submodule ℂ AlternatingLie)
    rw [← alternatingAdjoint_eq_neg30_eigenspace,
      ← alternatingBracket_ker_eq_zero_eigenspace]
    exact LieSubmodule.isCompl_toSubmodule.mpr isCompl_alternatingAdjoint_ker
  change LinearMap.trace ℂ AlternatingLie T = -7440
  rw [trace_eq_eigen_finrank_of_isCompl T (-30) 0 hcomp]
  change (-30 : ℂ) * Module.finrank ℂ AlternatingAdjointEigenspace +
    0 * Module.finrank ℂ AlternatingZeroEigenspace = -7440
  rw [← alternatingAdjoint_eq_neg30_eigenspace,
    ← alternatingBracket_ker_eq_zero_eigenspace]
  rw [alternatingAdjoint_finrank]
  norm_num

set_option maxHeartbeats 0 in
theorem trace_symmetricCasimir :
    LinearMap.trace ℂ SymmetricLie symmetricCasimir.toLinearMap = 7440 := by
  have hcomp : IsCompl Symmetric Alternating :=
    LieSubmodule.isCompl_toSubmodule.mpr isCompl_symmetric_alternating_complex
  have htrace := trace_eq_add_of_isCompl casimirInteraction Symmetric Alternating hcomp
    (fun _ ht => casimirInteraction_mem_symmetric ht)
    (fun _ ht => casimirInteraction_mem_alternating ht)
  change LinearMap.trace ℂ (GeckLie ⊗[ℂ] GeckLie) casimirInteraction =
    LinearMap.trace ℂ SymmetricLie symmetricCasimir.toLinearMap +
      LinearMap.trace ℂ AlternatingLie alternatingCasimir.toLinearMap at htrace
  rw [trace_casimirInteraction, trace_alternatingCasimir] at htrace
  linear_combination -htrace

noncomputable def metricTensor : GeckLie ⊗[ℂ] GeckLie :=
  (248 : ℂ)⁻¹ • element (killingForm ℂ GeckLie) killingNondegenerate

theorem metricTensor_mem_symmetric : metricTensor ∈ SymmetricLie := by
  rw [mem_symmetricSubmodule_iff]
  simp only [metricTensor, map_smul]
  change (248 : ℂ)⁻¹ • TensorProduct.comm ℂ GeckLie GeckLie
      (element (killingForm ℂ GeckLie) killingNondegenerate) =
    (248 : ℂ)⁻¹ • element (killingForm ℂ GeckLie) killingNondegenerate
  rw [element_comm (killingForm ℂ GeckLie) killingNondegenerate killingSymm]

theorem killingLinear_metricTensor : killingLinear metricTensor = 1 := by
  change TensorProduct.lift (killingForm ℂ GeckLie) metricTensor = 1
  rw [metricTensor, map_smul]
  rw [contraction_element (killingForm ℂ GeckLie) killingNondegenerate killingSymm]
  rw [geckLie_finrank]
  norm_num

theorem metricTensor_lie (z : LieAlgebra.e₈ ℂ) : ⁅z, metricTensor⁆ = 0 := by
  change ⁅certificate.toLieHom z, metricTensor⁆ = 0
  rw [metricTensor, lie_smul]
  rw [element_lie (killingForm ℂ GeckLie) killingNondegenerate killingSymm
    killingInvariant]
  simp

noncomputable def symmetricMetric :
    TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ →ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ SymmetricLie where
  toFun c :=
    let z := TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ c
    ⟨z • metricTensor, SymmetricLie.smul_mem z metricTensor_mem_symmetric⟩
  map_add' c d := Subtype.ext (add_smul
    (TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ c)
    (TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ d) metricTensor)
  map_smul' r c := Subtype.ext (mul_smul r
    (TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ c) metricTensor)
  map_lie' := by
    intro z c
    apply Subtype.ext
    change (0 : ℂ) • metricTensor = ⁅z,
      (TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ c) • metricTensor⁆
    rw [zero_smul, lie_smul, metricTensor_lie, smul_zero]

noncomputable def symmetricKillingHom :
    SymmetricLie →ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ where
  toLinearMap := symmetricKilling
  map_lie' := by
    intro z t
    change symmetricKilling ⁅z, t⁆ = 0
    change killingLinear ⁅z, (t : GeckLie ⊗[ℂ] GeckLie)⁆ = 0
    exact killingLinear_lie z t

@[simp]
theorem symmetricKilling_metric (c : TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ) :
    symmetricKillingHom (symmetricMetric c) = c := by
  apply (TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ).injective
  change symmetricKilling (symmetricMetric c) = c
  change killingLinear
    ((TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ c) • metricTensor) =
      TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ c
  rw [map_smul, killingLinear_metricTensor, smul_eq_mul, mul_one]

theorem symmetricMetric_injective : Function.Injective symmetricMetric := by
  intro c d h
  have := congrArg symmetricKillingHom h
  simpa using this

noncomputable def symmetricTrivial :
    LieSubmodule ℂ (LieAlgebra.e₈ ℂ) SymmetricLie := symmetricMetric.range

theorem symmetricTrivial_finrank : Module.finrank ℂ symmetricTrivial = 1 := by
  change Module.finrank ℂ symmetricMetric.toLinearMap.range = 1
  rw [LinearMap.finrank_range_of_inj symmetricMetric_injective]
  exact Module.finrank_self ℂ

set_option maxHeartbeats 0 in
noncomputable def symmetricTrivialEquiv :
    TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ ≃ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ symmetricTrivial where
  toLieModuleHom := LieModuleHom.codRestrict symmetricTrivial symmetricMetric
    (fun c ↦ show symmetricMetric c ∈ symmetricTrivial from ⟨c, rfl⟩)
  invFun t := symmetricKillingHom t
  left_inv := symmetricKilling_metric
  right_inv := by
    intro t
    rcases t.property with ⟨c, hc⟩
    apply Subtype.ext
    change symmetricMetric (symmetricKillingHom t) = (t : SymmetricLie)
    calc
      symmetricMetric (symmetricKillingHom t) =
          symmetricMetric (symmetricKillingHom (symmetricMetric c)) := by rw [hc]
      _ = symmetricMetric c := by rw [symmetricKilling_metric]
      _ = t := hc

theorem symmetricTrivial_isIrreducible :
    LieModule.IsIrreducible ℂ (LieAlgebra.e₈ ℂ) symmetricTrivial := by
  have hfin : Module.finrank ℂ
      (TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ) = 1 := by
    exact (TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ).finrank_eq.trans
      (Module.finrank_self ℂ)
  exact Submission.EnvelopingModule.LieModuleEquiv.isIrreducible_iff
    symmetricTrivialEquiv |>.mp
      (Submission.EnvelopingModule.isIrreducible_of_finrank_eq_one hfin)

set_option maxHeartbeats 0 in
theorem isCompl_symmetricTrivial_ker :
    IsCompl symmetricTrivial symmetricKillingKernel := by
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply le_antisymm
    · intro t ht
      rcases ht.1 with ⟨c, hc⟩
      have hzero : symmetricKilling t = 0 := ht.2
      have hczero : c = 0 := by
        calc
          c = symmetricKillingHom (symmetricMetric c) := (symmetricKilling_metric c).symm
          _ = symmetricKillingHom t := congrArg symmetricKillingHom hc
          _ = 0 := hzero
      have htzero : t = 0 := by
        rw [← hc]
        rw [hczero, map_zero]
      simp [htzero]
    · exact bot_le
  · apply top_unique
    intro t _
    rw [LieSubmodule.mem_sup]
    let a := symmetricMetric (symmetricKillingHom t)
    let k := t - a
    have ha : a ∈ symmetricTrivial := ⟨symmetricKillingHom t, rfl⟩
    have hk : k ∈ symmetricKillingKernel := by
      change symmetricKilling k = 0
      dsimp only [k, a]
      rw [map_sub]
      change symmetricKillingHom t - symmetricKillingHom
        (symmetricMetric (symmetricKillingHom t)) = 0
      rw [symmetricKilling_metric, sub_self]
    exact ⟨a, ha, k, hk, by dsimp only [k]; abel⟩

theorem casimirInteraction_metricTensor :
    casimirInteraction metricTensor = (-60 : ℂ) • metricTensor := by
  let B := killingForm ℂ GeckLie
  let hB := killingNondegenerate
  let Ω := interaction (M := GeckLie) (N := GeckLie) B hB
  have hzero : casimir (M := GeckLie ⊗[ℂ] GeckLie) B hB metricTensor = 0 := by
    simp only [casimir_apply]
    apply Finset.sum_eq_zero
    intro i _
    rw [metricTensor, lie_smul]
    rw [element_lie B hB killingSymm killingInvariant]
    simp
  have htensor := killing_casimir_tensor_adjoint (K := ℂ) (L := GeckLie) metricTensor
  change casimir (M := GeckLie ⊗[ℂ] GeckLie) B hB metricTensor =
    (2 : ℂ) • metricTensor + (2 : ℂ) • Ω metricTensor at htensor
  rw [hzero] at htensor
  change (60 : ℂ) • Ω metricTensor = (-60 : ℂ) • metricTensor
  have htwo : (2 : ℂ) • Ω metricTensor = -(2 : ℂ) • metricTensor := by
    calc
      (2 : ℂ) • Ω metricTensor =
          ((2 : ℂ) • metricTensor + (2 : ℂ) • Ω metricTensor) -
            (2 : ℂ) • metricTensor := by module
      _ = 0 - (2 : ℂ) • metricTensor := by rw [← htensor]
      _ = -(2 : ℂ) • metricTensor := by module
  calc
    (60 : ℂ) • Ω metricTensor =
        (30 : ℂ) • ((2 : ℂ) • Ω metricTensor) := by module
    _ = (30 : ℂ) • (-(2 : ℂ) • metricTensor) := by rw [htwo]
    _ = (-60 : ℂ) • metricTensor := by module

theorem symmetricCasimir_mem_killingKernel (t : SymmetricLie)
    (ht : t ∈ symmetricKillingKernel) :
    symmetricCasimir t ∈ symmetricKillingKernel := by
  change symmetricKilling (symmetricCasimir t) = 0
  change killingLinear (casimirInteraction (t : GeckLie ⊗[ℂ] GeckLie)) = 0
  rw [killingLinear_casimirInteraction]
  change (-60 : ℂ) * symmetricKilling t = 0
  rw [ht, mul_zero]

noncomputable def tracefreeCasimir :
    symmetricKillingKernel →ₗ⁅ℂ,LieAlgebra.e₈ ℂ⁆ symmetricKillingKernel where
  toLinearMap := symmetricCasimir.toLinearMap.restrict symmetricCasimir_mem_killingKernel
  map_lie' := by
    intro z t
    apply Subtype.ext
    exact symmetricCasimir.map_lie z t

abbrev Symmetric3875 := lieEigenspace tracefreeCasimir (-12 : ℂ)

abbrev Symmetric27000 := lieEigenspace tracefreeCasimir (2 : ℂ)

theorem symmetricCasimir_metric
    (c : TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ) :
    symmetricCasimir (symmetricMetric c) =
      (-60 : ℂ) • symmetricMetric c := by
  apply Subtype.ext
  change casimirInteraction
      ((TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ c) • metricTensor) =
    (-60 : ℂ) •
      ((TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ c) • metricTensor)
  rw [map_smul, casimirInteraction_metricTensor]
  module

theorem symmetricCasimir_mem_trivial (t : SymmetricLie)
    (ht : t ∈ symmetricTrivial) : symmetricCasimir t ∈ symmetricTrivial := by
  rcases ht with ⟨c, hc⟩
  rw [← hc, symmetricCasimir_metric]
  exact symmetricTrivial.smul_mem _ ⟨c, rfl⟩

noncomputable def symmetricTrivialCasimir : Module.End ℂ symmetricTrivial :=
  symmetricCasimir.toLinearMap.restrict symmetricCasimir_mem_trivial

noncomputable def symmetricMetricEquiv :
    TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ ≃ₗ[ℂ] symmetricTrivial :=
  LinearEquiv.ofLeftInverse
    (f := symmetricMetric.toLinearMap)
    (g := fun t : SymmetricLie => symmetricKillingHom t)
    (fun c => symmetricKilling_metric c)

set_option maxHeartbeats 400000 in
theorem trace_symmetricTrivialCasimir :
    LinearMap.trace ℂ symmetricTrivial symmetricTrivialCasimir = -60 := by
  letI : Module.Finite ℂ (TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ) :=
    Module.Finite.equiv (TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ).symm
  let e := symmetricMetricEquiv
  have hconj : e.symm.conj symmetricTrivialCasimir =
      (-60 : ℂ) • (LinearMap.id :
        Module.End ℂ (TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ)) := by
    apply LinearMap.ext
    intro c
    change symmetricKillingHom (symmetricCasimir (symmetricMetric c)) = (-60 : ℂ) • c
    rw [symmetricCasimir_metric, map_smul, symmetricKilling_metric]
  have hfin : Module.finrank ℂ (TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ) = 1 := by
    calc
      Module.finrank ℂ (TrivialLieModule ℂ (LieAlgebra.e₈ ℂ) ℂ) =
          Module.finrank ℂ ℂ :=
        (TrivialLieModule.equiv ℂ (LieAlgebra.e₈ ℂ) ℂ).finrank_eq
      _ = 1 := Module.finrank_self ℂ
  rw [← LinearMap.trace_conj' symmetricTrivialCasimir e.symm, hconj, map_smul,
    LinearMap.trace_id, hfin]
  norm_num

set_option maxHeartbeats 400000 in
theorem trace_symmetricCasimir_decomp :
    LinearMap.trace ℂ SymmetricLie symmetricCasimir.toLinearMap =
      LinearMap.trace ℂ symmetricTrivial symmetricTrivialCasimir +
        LinearMap.trace ℂ symmetricKillingKernel tracefreeCasimir.toLinearMap := by
  exact trace_eq_add_of_isCompl symmetricCasimir.toLinearMap
    (symmetricTrivial : Submodule ℂ SymmetricLie)
    (symmetricKillingKernel : Submodule ℂ SymmetricLie)
    (LieSubmodule.isCompl_toSubmodule.mpr isCompl_symmetricTrivial_ker)
    symmetricCasimir_mem_trivial symmetricCasimir_mem_killingKernel

set_option maxHeartbeats 400000 in
theorem trace_tracefreeCasimir :
    LinearMap.trace ℂ symmetricKillingKernel tracefreeCasimir.toLinearMap = 7500 := by
  linear_combination -trace_symmetricCasimir_decomp + trace_symmetricCasimir -
    trace_symmetricTrivialCasimir

theorem bracketLinear_eq_zero_of_mem_symmetric
    {t : GeckLie ⊗[ℂ] GeckLie} (ht : t ∈ SymmetricLie) :
    bracketLinear t = 0 := by
  have h := bracketLinear_comm t
  have ht' := (mem_symmetricSubmodule_iff (R := ℂ)
    (L := LieAlgebra.e₈ ℂ) (M := GeckLie) t).mp ht
  rw [ht'] at h
  have hadd : bracketLinear t + bracketLinear t = 0 := by
    calc
      bracketLinear t + bracketLinear t =
          -bracketLinear t + bracketLinear t :=
        congrArg (fun z => z + bracketLinear t) h
      _ = 0 := neg_add_cancel _
  have htwo : (2 : ℂ) • bracketLinear t = 0 := by
    simpa only [two_smul] using hadd
  exact (smul_eq_zero.mp htwo).resolve_left (by norm_num)

theorem adjoint_tensor_identity_of_basis {ι : Type*} (b : Basis ι ℂ GeckLie)
    (hidentity : ∀ i j,
      casimirInteraction (casimirInteraction (b i ⊗ₜ[ℂ] b j)) =
        (12 : ℂ) • ((b i ⊗ₜ[ℂ] b j) +
          TensorProduct.comm ℂ GeckLie GeckLie (b i ⊗ₜ[ℂ] b j)) +
          (2976 : ℂ) • (killingLinear (b i ⊗ₜ[ℂ] b j) • metricTensor) +
          (600 : ℂ) • geckCoBracket (bracketLinear (b i ⊗ₜ[ℂ] b j)) -
          (10 : ℂ) • casimirInteraction (b i ⊗ₜ[ℂ] b j)) :
    ∀ t : GeckLie ⊗[ℂ] GeckLie,
      casimirInteraction (casimirInteraction t) =
        (12 : ℂ) • (t + TensorProduct.comm ℂ GeckLie GeckLie t) +
          (2976 : ℂ) • (killingLinear t • metricTensor) +
          (600 : ℂ) • geckCoBracket (bracketLinear t) -
          (10 : ℂ) • casimirInteraction t := by
  let metricTerm : Module.End ℂ (GeckLie ⊗[ℂ] GeckLie) :=
    killingLinear.smulRight metricTensor
  let lhs : Module.End ℂ (GeckLie ⊗[ℂ] GeckLie) :=
    casimirInteraction * casimirInteraction
  let rhs : Module.End ℂ (GeckLie ⊗[ℂ] GeckLie) :=
    (12 : ℂ) • (LinearMap.id + (TensorProduct.comm ℂ GeckLie GeckLie).toLinearMap) +
      (2976 : ℂ) • metricTerm +
      (600 : ℂ) • geckCoBracket.comp bracketLinear -
      (10 : ℂ) • casimirInteraction
  have hmaps : lhs = rhs := by
    apply (b.tensorProduct b).ext
    rintro ⟨i, j⟩
    simpa [lhs, rhs, metricTerm, Basis.tensorProduct_apply,
      LinearMap.smulRight_apply] using hidentity i j
  intro t
  exact LinearMap.congr_fun hmaps t

noncomputable def geckLieBasis : Basis (Fin 248) ℂ GeckLie :=
  Module.finBasisOfFinrankEq ℂ GeckLie geckLie_finrank

def GeckBasisIdentity : Prop :=
  ∀ i j : Fin 248,
      casimirInteraction (casimirInteraction (geckLieBasis i ⊗ₜ[ℂ] geckLieBasis j)) =
        (12 : ℂ) • ((geckLieBasis i ⊗ₜ[ℂ] geckLieBasis j) +
          TensorProduct.comm ℂ GeckLie GeckLie
            (geckLieBasis i ⊗ₜ[ℂ] geckLieBasis j)) +
          (2976 : ℂ) •
            (killingLinear (geckLieBasis i ⊗ₜ[ℂ] geckLieBasis j) • metricTensor) +
          (600 : ℂ) • geckCoBracket
            (bracketLinear (geckLieBasis i ⊗ₜ[ℂ] geckLieBasis j)) -
          (10 : ℂ) • casimirInteraction (geckLieBasis i ⊗ₜ[ℂ] geckLieBasis j)

theorem adjoint_tensor_identity_of_geck_basis (hidentity : GeckBasisIdentity) :
    ∀ t : GeckLie ⊗[ℂ] GeckLie,
      casimirInteraction (casimirInteraction t) =
        (12 : ℂ) • (t + TensorProduct.comm ℂ GeckLie GeckLie t) +
          (2976 : ℂ) • (killingLinear t • metricTensor) +
          (600 : ℂ) • geckCoBracket (bracketLinear t) -
          (10 : ℂ) • casimirInteraction t :=
  adjoint_tensor_identity_of_basis geckLieBasis hidentity

set_option maxHeartbeats 4000000 in
theorem tracefree_quadratic_of_adjoint_tensor_identity
    (hidentity : ∀ t : GeckLie ⊗[ℂ] GeckLie,
      casimirInteraction (casimirInteraction t) =
        (12 : ℂ) • (t + TensorProduct.comm ℂ GeckLie GeckLie t) +
          (2976 : ℂ) • (killingLinear t • metricTensor) +
          (600 : ℂ) • geckCoBracket (bracketLinear t) -
          (10 : ℂ) • casimirInteraction t) :
    (tracefreeCasimir.toLinearMap + (12 : ℂ) • LinearMap.id) *
      (tracefreeCasimir.toLinearMap - (2 : ℂ) • LinearMap.id) = 0 := by
  apply LinearMap.ext
  intro t
  have hs : TensorProduct.comm ℂ GeckLie GeckLie
      (t : GeckLie ⊗[ℂ] GeckLie) = t := by
    exact (mem_symmetricSubmodule_iff (R := ℂ)
      (L := LieAlgebra.e₈ ℂ) (M := GeckLie) t).mp (t : SymmetricLie).property
  have hk : killingLinear (t : GeckLie ⊗[ℂ] GeckLie) = 0 := t.property
  have hb : bracketLinear (t : GeckLie ⊗[ℂ] GeckLie) = 0 :=
    bracketLinear_eq_zero_of_mem_symmetric (t : SymmetricLie).property
  have hsummand :
      (12 : ℂ) • ((t : GeckLie ⊗[ℂ] GeckLie) +
        TensorProduct.comm ℂ GeckLie GeckLie t) = (24 : ℂ) • t := by
    rw [hs]
    module
  have hmetric :
      (2976 : ℂ) • (killingLinear t • metricTensor) = 0 := by
    rw [hk, zero_smul, smul_zero]
  have hbracket :
      (600 : ℂ) • geckCoBracket (bracketLinear t) = 0 := by
    rw [hb, map_zero, smul_zero]
  have hid := hidentity (t : GeckLie ⊗[ℂ] GeckLie)
  have hid' : casimirInteraction (casimirInteraction (t : GeckLie ⊗[ℂ] GeckLie)) =
      (24 : ℂ) • t - (10 : ℂ) • casimirInteraction t := by
    calc
      casimirInteraction (casimirInteraction (t : GeckLie ⊗[ℂ] GeckLie)) =
          (12 : ℂ) •
              ((t : GeckLie ⊗[ℂ] GeckLie) +
                TensorProduct.comm ℂ GeckLie GeckLie t) +
            (2976 : ℂ) • (killingLinear t • metricTensor) +
            (600 : ℂ) • geckCoBracket (bracketLinear t) -
            (10 : ℂ) • casimirInteraction t := hid
      _ = (24 : ℂ) • t - (10 : ℂ) • casimirInteraction t := by
        rw [hsummand, hmetric, hbracket]
        module
  apply Subtype.ext
  apply Subtype.ext
  change casimirInteraction
      (casimirInteraction (t : GeckLie ⊗[ℂ] GeckLie) - (2 : ℂ) • t) +
      (12 : ℂ) • (casimirInteraction (t : GeckLie ⊗[ℂ] GeckLie) - (2 : ℂ) • t) = 0
  rw [map_sub, map_smul]
  calc
    casimirInteraction (casimirInteraction (t : GeckLie ⊗[ℂ] GeckLie)) -
          (2 : ℂ) • casimirInteraction t +
        (12 : ℂ) • (casimirInteraction t - (2 : ℂ) • t) =
      ((24 : ℂ) • t - (10 : ℂ) • casimirInteraction t) -
          (2 : ℂ) • casimirInteraction t +
        (12 : ℂ) • (casimirInteraction t - (2 : ℂ) • t) :=
      congrArg (fun z => z - (2 : ℂ) • casimirInteraction t +
        (12 : ℂ) • (casimirInteraction t - (2 : ℂ) • t)) hid'
    _ = 0 := by module

theorem tracefree_eigenspaces_isCompl
    (hpoly : (tracefreeCasimir.toLinearMap + (12 : ℂ) • LinearMap.id) *
      (tracefreeCasimir.toLinearMap - (2 : ℂ) • LinearMap.id) = 0) :
    IsCompl Symmetric3875 Symmetric27000 := by
  rw [← LieSubmodule.isCompl_toSubmodule]
  apply isCompl_eigenspaces_of_mul_eq_zero tracefreeCasimir.toLinearMap (by norm_num)
  have hfirst : tracefreeCasimir.toLinearMap - (-12 : ℂ) • LinearMap.id =
      tracefreeCasimir.toLinearMap + (12 : ℂ) • LinearMap.id := by
    module
  calc
    (tracefreeCasimir.toLinearMap - (-12 : ℂ) • LinearMap.id) *
        (tracefreeCasimir.toLinearMap - (2 : ℂ) • LinearMap.id) =
      (tracefreeCasimir.toLinearMap + (12 : ℂ) • LinearMap.id) *
        (tracefreeCasimir.toLinearMap - (2 : ℂ) • LinearMap.id) :=
      congrArg (fun S => S *
        (tracefreeCasimir.toLinearMap - (2 : ℂ) • LinearMap.id)) hfirst
    _ = 0 := hpoly

theorem symmetric_eigenspace_finranks
    (hpoly : (tracefreeCasimir.toLinearMap + (12 : ℂ) • LinearMap.id) *
      (tracefreeCasimir.toLinearMap - (2 : ℂ) • LinearMap.id) = 0) :
    Module.finrank ℂ Symmetric3875 = 3875 ∧
      Module.finrank ℂ Symmetric27000 = 27000 := by
  have hcompl := tracefree_eigenspaces_isCompl hpoly
  have hcompl' : IsCompl
      (Module.End.eigenspace tracefreeCasimir.toLinearMap (-12 : ℂ))
      (Module.End.eigenspace tracefreeCasimir.toLinearMap (2 : ℂ)) :=
    LieSubmodule.isCompl_toSubmodule.mpr hcompl
  have hsum : Module.finrank ℂ Symmetric3875 + Module.finrank ℂ Symmetric27000 =
      Module.finrank ℂ symmetricKillingKernel :=
    Submodule.finrank_add_eq_of_isCompl hcompl'
  have hsum' : Module.finrank ℂ Symmetric3875 + Module.finrank ℂ Symmetric27000 =
      30875 := hsum.trans symmetricKilling_ker_finrank
  have htrace := trace_eq_eigen_finrank_of_isCompl tracefreeCasimir.toLinearMap
    (-12 : ℂ) (2 : ℂ) hcompl'
  have htraceC : (-12 : ℂ) * Module.finrank ℂ Symmetric3875 +
      2 * Module.finrank ℂ Symmetric27000 = 7500 :=
    htrace.symm.trans trace_tracefreeCasimir
  have htraceZ : (-12 : ℤ) * Module.finrank ℂ Symmetric3875 +
      2 * Module.finrank ℂ Symmetric27000 = 7500 := by
    exact_mod_cast htraceC
  constructor <;> omega

theorem symmetric_eigenspace_finranks_of_geck_basis
    (hidentity : GeckBasisIdentity) :
    Module.finrank ℂ Symmetric3875 = 3875 ∧
      Module.finrank ℂ Symmetric27000 = 27000 :=
  symmetric_eigenspace_finranks
    (tracefree_quadratic_of_adjoint_tensor_identity
      (adjoint_tensor_identity_of_geck_basis hidentity))

end

end Submission.GeckAdjointTensor
