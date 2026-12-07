import Mathlib.Algebra.Lie.Submodule
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable
import Mathlib.LinearAlgebra.Trace

namespace Submission.CasimirSpectral

variable {K L M : Type*} [Field K] [LieRing L] [LieAlgebra K L]
  [AddCommGroup M] [Module K M] [LieRingModule L M] [LieModule K L M]

noncomputable def lieEigenspace (f : M →ₗ⁅K,L⁆ M) (a : K) : LieSubmodule K L M where
  __ := Module.End.eigenspace (f.toLinearMap : Module.End K M) a
  lie_mem := by
    intro x m hm
    have hm' : f m = a • m := Module.End.mem_eigenspace_iff.mp hm
    apply Module.End.mem_eigenspace_iff.mpr
    change f ⁅x, m⁆ = a • ⁅x, m⁆
    rw [f.map_lie, hm', lie_smul]

set_option linter.unusedSectionVars false in
@[simp]
theorem mem_lieEigenspace_iff (f : M →ₗ⁅K,L⁆ M) (a : K) (m : M) :
    m ∈ lieEigenspace f a ↔ f m = a • m :=
  Module.End.mem_eigenspace_iff

variable [Module.Finite K M]

/-- A Lie-module endomorphism of a finite-dimensional irreducible module over an
algebraically closed field is scalar. -/
theorem lieModuleHom_eq_smul_id [IsAlgClosed K] [Nontrivial M]
    (f : M →ₗ⁅K,L⁆ M) (irreducible : LieModule.IsIrreducible K L M) :
    ∃ a : K, f.toLinearMap = a • LinearMap.id := by
  letI : LieModule.IsIrreducible K L M := irreducible
  obtain ⟨a, ha⟩ := Module.End.exists_eigenvalue (f.toLinearMap : Module.End K M)
  have ha' : lieEigenspace f a ≠ ⊥ := by
    intro hbot
    apply ha
    rw [Submodule.eq_bot_iff]
    intro m hm
    have hm' : m ∈ lieEigenspace f a := hm
    rw [hbot] at hm'
    simpa using hm'
  have htop : lieEigenspace f a = ⊤ :=
    (IsSimpleOrder.eq_bot_or_eq_top (lieEigenspace f a)).resolve_left ha'
  refine ⟨a, LinearMap.ext fun m ↦ ?_⟩
  have hm : m ∈ lieEigenspace f a := by
    rw [htop]
    exact Submodule.mem_top
  simpa using (mem_lieEigenspace_iff f a m).mp hm

theorem lieModuleHom_eq_smul_id_of_apply [IsAlgClosed K] [Nontrivial M]
    (f : M →ₗ⁅K,L⁆ M) (irreducible : LieModule.IsIrreducible K L M)
    {a : K} {m : M} (hm : m ≠ 0) (hfm : f m = a • m) :
    f.toLinearMap = a • LinearMap.id := by
  obtain ⟨b, hb⟩ := lieModuleHom_eq_smul_id f irreducible
  have hbm := LinearMap.congr_fun hb m
  have hba : b = a := by
    apply smul_left_injective K hm
    simpa using hbm.symm.trans hfm
  simpa [hba] using hb

variable [Module.Free K M]

omit [Module.Free K M] in
theorem trace_eq_add_of_isCompl (T : Module.End K M)
    (p q : Submodule K M) (h : IsCompl p q)
    (hp : ∀ x ∈ p, T x ∈ p) (hq : ∀ x ∈ q, T x ∈ q) :
    LinearMap.trace K M T =
      LinearMap.trace K p (T.restrict hp) + LinearMap.trace K q (T.restrict hq) := by
  let F := T.restrict hp
  let G := T.restrict hq
  let psi := F.prodMap G
  let e := Submodule.prodEquivOfIsCompl p q h
  have hpsi : psi = e.symm.conj T := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply e.injective
    change e (F x, G y) = e (e.symm (T (e (x, y))))
    rw [e.apply_symm_apply]
    change T (x : M) + T (y : M) = T ((x : M) + (y : M))
    exact (map_add T _ _).symm
  rw [← LinearMap.trace_conj' T e.symm, ← hpsi, LinearMap.trace_prodMap']

omit [Module.Free K M] [Module.Finite K M] in
theorem isCompl_eigenspaces_of_mul_eq_zero (T : Module.End K M) {a b : K}
    (hab : a ≠ b)
    (hpoly : (T - a • LinearMap.id) * (T - b • LinearMap.id) = 0) :
    IsCompl (T.eigenspace a) (T.eigenspace b) := by
  have hba : b - a ≠ 0 := sub_ne_zero.mpr (Ne.symm hab)
  have hrel (x : M) : T (T x) - (a + b) • T x + (a * b) • x = 0 := by
    have h := LinearMap.congr_fun hpoly x
    simp only [Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
      LinearMap.id_apply, LinearMap.zero_apply] at h
    calc
      T (T x) - (a + b) • T x + (a * b) • x =
          T (T x - b • x) - a • (T x - b • x) := by
        rw [map_sub, map_smul]
        module
      _ = 0 := h
  refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩
  · apply le_antisymm
    · intro x hx
      have ha : T x = a • x := Module.End.mem_eigenspace_iff.mp hx.1
      have hb : T x = b • x := Module.End.mem_eigenspace_iff.mp hx.2
      have hz : (a - b) • x = 0 := by
        calc
          (a - b) • x = a • x - b • x := by rw [sub_smul]
          _ = T x - T x := by rw [← ha, ← hb]
          _ = 0 := sub_self _
      have hx0 : x = 0 := (smul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr hab)
      simp [hx0]
    · exact bot_le
  · apply top_unique
    intro x _
    let u := (b - a)⁻¹ • (b • x - T x)
    let v := (b - a)⁻¹ • (T x - a • x)
    have hu : u ∈ T.eigenspace a := by
      apply Submodule.smul_mem
      rw [Module.End.mem_eigenspace_iff]
      have hr := hrel x
      apply sub_eq_zero.mp
      calc
        T (b • x - T x) - a • (b • x - T x) =
            -(T (T x) - (a + b) • T x + (a * b) • x) := by
          rw [map_sub, map_smul]
          module
        _ = 0 := by rw [hr, neg_zero]
    have hv : v ∈ T.eigenspace b := by
      apply Submodule.smul_mem
      rw [Module.End.mem_eigenspace_iff]
      have hr := hrel x
      apply sub_eq_zero.mp
      calc
        T (T x - a • x) - b • (T x - a • x) =
            T (T x) - (a + b) • T x + (a * b) • x := by
          rw [map_sub, map_smul]
          module
        _ = 0 := hr
    rw [Submodule.mem_sup]
    refine ⟨u, hu, v, hv, ?_⟩
    calc
      u + v = (b - a)⁻¹ • ((b - a) • x) := by
        dsimp only [u, v]
        module
      _ = ((b - a)⁻¹ * (b - a)) • x := by rw [smul_smul]
      _ = x := by rw [inv_mul_cancel₀ hba, one_smul]

omit [Module.Free K M] in
theorem trace_eq_eigen_finrank_of_isCompl (T : Module.End K M) (a b : K)
    (h : IsCompl (T.eigenspace a) (T.eigenspace b)) :
    LinearMap.trace K M T =
      a * Module.finrank K (T.eigenspace a) +
        b * Module.finrank K (T.eigenspace b) := by
  let p := T.eigenspace a
  let q := T.eigenspace b
  have hp : ∀ x ∈ p, T x ∈ p := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hx, map_smul, hx]
  have hq : ∀ x ∈ q, T x ∈ q := by
    intro x hx
    rw [Module.End.mem_eigenspace_iff] at hx ⊢
    rw [hx, map_smul, hx]
  let F := T.restrict hp
  let G := T.restrict hq
  let psi := F.prodMap G
  let e := Submodule.prodEquivOfIsCompl p q h
  have hpsi : psi = e.symm.conj T := by
    apply LinearMap.ext
    rintro ⟨x, y⟩
    apply e.injective
    change e (F x, G y) = e (e.symm (T (e (x, y))))
    rw [e.apply_symm_apply]
    change T (x : M) + T (y : M) = T ((x : M) + (y : M))
    exact (map_add T _ _).symm
  have hF : F = a • LinearMap.id := by
    ext x
    change T (x : M) = a • (x : M)
    exact Module.End.mem_eigenspace_iff.mp x.property
  have hG : G = b • LinearMap.id := by
    ext x
    change T (x : M) = b • (x : M)
    exact Module.End.mem_eigenspace_iff.mp x.property
  rw [← LinearMap.trace_conj' T e.symm, ← hpsi, LinearMap.trace_prodMap', hF, hG,
    map_smul, map_smul, LinearMap.trace_id, LinearMap.trace_id]
  simp only [smul_eq_mul]
  rfl

end Submission.CasimirSpectral
