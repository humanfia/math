import Mathlib.Analysis.Convex.Radon
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! # A sparse adjoint test for a common approximate Newton correction

The rows need no topology. A witness to each signed combination of at most
d + 1 rows suffices, and the witnesses can be different for every combination.
The convex set of coefficients may also impose side conditions.
-/
open Set Module
open scoped Pointwise
set_option autoImplicit false
noncomputable section
namespace Submission.Lib.CliffordNewton

variable {I E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set E} {r e : I → ℝ} {L : I → E →ₗ[ℝ] ℝ}

/-- One linear inequality per sparse signed combination of the rows. -/
def Tests (K : Set E) (r e : I → ℝ) (L : I → E →ₗ[ℝ] ℝ) : Prop :=
  ∀ s : Finset I, s.card ≤ finrank ℝ E + 1 → ∀ w : s → ℝ, ∃ x ∈ K,
    ∑ i : s, w i * (r i + L i x) ≤ ∑ i : s, |w i| * e i

theorem restricted (hc : Convex ℝ K) (hk : IsCompact K) (he : ∀ i, 0 ≤ e i)
    (ht : Tests K r e L) (s : Finset I) (hs : s.card ≤ finrank ℝ E + 1) :
    ∃ x ∈ K, ∀ i ∈ s, |r i + L i x| ≤ e i := by
  classical
  let T : E →ₗ[ℝ] (s → ℝ) := LinearMap.pi (fun i : s => L i)
  let B := Icc (fun i : s => -e i) (fun i : s => e i)
  have hcv : Convex ℝ (T '' K + B) := (hc.linear_image T).add (convex_Icc _ _)
  have hcp : IsCompact (T '' K + B) :=
    (hk.image T.continuous_of_finiteDimensional).add isCompact_Icc
  by_cases h : (fun i : s => -r i) ∈ T '' K + B
  · obtain ⟨_,⟨x,hx,rfl⟩,y,hy,hh⟩ := Set.mem_add.mp h
    refine ⟨x,hx,fun i hi => ?_⟩
    let j : s := ⟨i,hi⟩
    have hv : L i x + y j = -r i := congrFun hh j
    have hd : -e i ≤ y j := hy.1 j
    have hu : y j ≤ e i := hy.2 j
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  obtain ⟨f,u,hf,hf'⟩ := geometric_hahn_banach_point_closed hcv hcp.isClosed h
  let w : s → ℝ := fun i => f (Pi.basisFun ℝ s i)
  have repr (v : s → ℝ) : f v = ∑ i, w i * v i := by
    simpa only [map_sum,map_smul,Pi.basisFun_repr,smul_eq_mul,mul_comm,w] using
      (congrArg f ((Pi.basisFun ℝ s).sum_repr v)).symm
  obtain ⟨x,hx,hl⟩ := ht s hs w
  let y : s → ℝ := fun i => if 0 ≤ w i then -e i else e i
  have hy : y ∈ B := by
    constructor <;> intro i <;> dsimp only [y] <;> split <;> linarith [he i]
  have hm := hf.trans (hf' (T x + y) (Set.mem_add.mpr ⟨T x,⟨x,hx,rfl⟩,y,hy,rfl⟩))
  exfalso
  apply (not_le.mpr hm)
  rw [repr,repr]
  have eq : ∀ i : s, w i * (T x + y) i - w i * -r i =
      w i * (r i + L i x) - |w i| * e i := by
    intro i
    change w i * (L i x + y i) - _ = _
    dsimp only [y]
    split
    · rw [abs_of_nonneg (by assumption)]
      ring
    · rw [abs_of_neg (lt_of_not_ge (by assumption))]
      ring
  rw [← sub_nonpos,← Finset.sum_sub_distrib]
  simp_rw [eq]
  rwa [Finset.sum_sub_distrib,sub_nonpos]

theorem common (hc : Convex ℝ K) (hk : IsCompact K) (he : ∀ i, 0 ≤ e i)
    (ht : Tests K r e L) : ∃ x ∈ K, ∀ i, |r i + L i x| ≤ e i := by
  let S (i : I) := K ∩ (L i ⁻¹' Icc (-e i - r i) (e i - r i))
  have cv (i : I) : Convex ℝ (S i) := hc.inter ((convex_Icc _ _).linear_preimage _)
  have cp (i : I) : IsCompact (S i) :=
    hk.inter_right (isClosed_Icc.preimage (L i).continuous_of_finiteDimensional)
  have eq (i : I) (x : E) : x ∈ S i ↔ x ∈ K ∧ |r i + L i x| ≤ e i := by
    simp only [S,mem_inter_iff,mem_preimage,mem_Icc,abs_le]
    exact and_congr_right fun _ => by constructor <;> rintro ⟨_,_⟩ <;> constructor <;> linarith
  obtain ⟨x,hx⟩ := Convex.helly_theorem_compact' cv cp (fun s hs => by
    obtain ⟨v,hv,hu⟩ := restricted hc hk he ht s hs
    exact ⟨v,mem_iInter₂.mpr (fun i hi => (eq _ _).mpr ⟨hv,hu i hi⟩)⟩)
  rcases isEmpty_or_nonempty I with hi | hi
  · obtain ⟨v,hv,_⟩ := restricted hc hk he ht ∅ (by simp)
    exact ⟨v,hv,fun j => isEmptyElim j⟩
  · have h (j : I) := (eq j x).mp (mem_iInter.mp hx j)
    exact ⟨x,(h hi.some).1,fun j => (h j).2⟩

end Submission.Lib.CliffordNewton
