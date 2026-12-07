import Submission.Lib.ModTwoRectangleHomology.ReducedChains

-- Adapted from: here:o017
-- x0074, commit 01ce592, TwoOpenChains.lean

/-! # Subdividing cycles and fillings on the union of two open sets -/

namespace Submission.Lib.ModTwoRectangleHomology.ReducedChains

open Set Function Submission.Lib.ModTwoCech Submission.Lib.ModTwoSingularChains
open scoped SimplexSet
attribute [local instance] chainGroup chainModule

noncomputable section

variable {X : Type*} [TopologicalSpace X] {s t : Set X}
variable (hs : IsOpen s) (ht : IsOpen t)

def pairCover : Cover ↥(s ∪ t) where
  size := 2
  patch := ![Subtype.val ⁻¹' s, Subtype.val ⁻¹' t]
  isOpen_patch i := by fin_cases i; exacts [hs.preimage continuous_subtype_val, ht.preimage continuous_subtype_val]
  cover x := by rcases x.property with h | h; exacts [⟨0,h⟩, ⟨1,h⟩]

theorem small_pair_iff {n : ℕ} (σ : SingularSimplex ↥(s ∪ t) n) :
    Small (pairCover hs ht) σ ↔ (∀ a, (σ a).val ∈ s) ∨ (∀ a, (σ a).val ∈ t) := by
  constructor
  · rintro ⟨i, hi⟩
    change Fin 2 at i
    fin_cases i; exacts [Or.inl hi, Or.inr hi]
  · rintro (h|h)
    exacts [⟨(0 : Fin 2),h⟩, ⟨(1 : Fin 2),h⟩]

theorem small_pair_image (n : ℕ) :
    (smallChains (pairCover hs ht) n).map (incl (s ∪ t) n) = carried s n ⊔ carried t n := by
  change (Finsupp.supported F F _).map _ = Finsupp.supported F F _ ⊔ Finsupp.supported F F _
  rw [← Finsupp.supported_union, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
      Submodule.map_span]
  congr 1
  ext z
  constructor
  · rintro ⟨_, ⟨σ, hσ, rfl⟩, rfl⟩
    exact ⟨_, (small_pair_iff hs ht σ).mp hσ, (inducedChain_simplex _ _ σ).symm⟩
  · rintro ⟨σ, hσ, rfl⟩
    have h : (∀ a, σ a ∈ s) ∨ (∀ a, σ a ∈ t) := hσ
    let τ : SingularSimplex ↥(s ∪ t) n := ⟨fun a =>
      ⟨σ a, h.elim (fun h => Or.inl (h a)) (fun h => Or.inr (h a))⟩, σ.continuous.subtype_mk _⟩
    exact ⟨_, ⟨τ, (small_pair_iff hs ht τ).mpr h, rfl⟩, inducedChain_simplex _ _ τ⟩

local instance : Subsingleton (Simplex 0)  := by
  change Subsingleton ↥(SimplexSet ℝ (Fin 1))
  exact ⟨fun a b => Subtype.ext (funext (fun i => (SimplexSet.eq_one_of_unique a i).trans (SimplexSet.eq_one_of_unique b i).symm))⟩

private theorem small_points (V : Cover X) (z : Chains X 0) : z ∈ smallChains V 0 := by
  intro σ _
  obtain ⟨i, hi⟩ := V.cover (σ (stdVertices 0 0))
  exact ⟨i, fun a => Subsingleton.elim a (stdVertices 0 0) ▸ hi⟩

private theorem subdivision_point (k : ℕ) (z : Chains X 0) : subdivision X k 0 z = z := by
  apply LinearMap.congr_fun (g := LinearMap.id)
  apply chainMap_ext
  intro σ
  have h : formalSubdivision (simplexCenter 0) 1 (formalSimplex (stdVertices 0)) =
      formalSimplex (stdVertices 0) := by
    rw [formalSubdivision_simplex_succ, formalSubdivision_zero, formalBoundary_simplex]
    rw [Fin.sum_univ_one]
    simp only [Fin.val_zero, pow_zero, one_smul, formalCone_simplex]
    congr 1
    ext i t
    exact congrArg (fun v : Simplex 0 => v t) (Subsingleton.elim _ _)
  rw [subdivision_simplex, Function.iterate_fixed h, affineChainMap_stdVertices, inducedChain_simplex]
  rfl

include hs ht in
/-- A cycle carried by the union is homologous there to a sum carried by the two sets. -/
theorem decompose_cycle (n : ℕ) {z : C X (n+1)} (hz : z ∈ cycles (s ∪ t) (n+1)) :
    ∃ a ∈ carrier s (n+1), ∃ b ∈ carrier t (n+1),
      z - (a+b) ∈ boundaries (s ∪ t) (n+1) ∧ d X n (a+b) = 0 := by
  have hc : z ∈ (incl (s ∪ t) n).range := (range_incl (s ∪ t) n).symm ▸ hz.1
  obtain ⟨v, rfl⟩ := hc
  have hm : ∃ c ∈ smallChains (pairCover hs ht) n, ∃ b : Chains ↥(s ∪ t) (n+1),
      bd _ n b = v-c := by
    cases n with
    | zero => exact ⟨v, small_points _ _, 0, by simp⟩
    | succ n =>
      have hv := (incl_injective (s ∪ t) n) ((bd_incl _ _ v).symm.trans (hz.2.trans (map_zero _).symm))
      obtain ⟨c, hc, _, h⟩ := exists_small_representative (pairCover hs ht) _ hv
      exact ⟨c, hc, h⟩
  obtain ⟨c, hc, w, hw⟩ := hm
  have hc' : incl (s ∪ t) n c ∈ carried s n ⊔ carried t n := small_pair_image hs ht n ▸ ⟨_, hc, rfl⟩
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp hc'
  refine ⟨a, ha, b, hb, ?_, ?_⟩
  · refine ⟨incl (s ∪ t) (n+1) w, ?_, ?_⟩
    · change _ ∈ carried _ _
      rw [← range_incl]
      exact ⟨_, rfl⟩
    · change bd _ _ _ = _
      rw [bd_incl, hw, map_sub, he]
  · have hd : d X n (incl (s ∪ t) n v - (a+b)) = 0 := by
      rw [he, ← map_sub, ← hw, ← bd_incl]
      exact d_d (X := X) n _
    rw [map_sub, show d X n (incl (s ∪ t) n v) = 0 from hz.2, zero_sub, neg_eq_zero] at hd
    exact hd

include hs ht in
/-- A sum of chains in the two sets which bounds in their union has a filling on the two sets. -/
theorem decompose_filling (n : ℕ) {z : C X (n+1)} (hz : z ∈ carrier s (n+1) ⊔ carrier t (n+1))
    (hb : z ∈ boundaries (s ∪ t) (n+1)) :
    ∃ a ∈ carrier s (n+2), ∃ b ∈ carrier t (n+2), d X (n+1) (a+b) = z := by
  change z ∈ carried s n ⊔ carried t n at hz
  rw [← small_pair_image hs ht n] at hz
  obtain ⟨v, hv, rfl⟩ := hz
  obtain ⟨w, hw, hbd⟩ := hb
  change w ∈ carried _ _ at hw
  rw [← range_incl] at hw
  obtain ⟨b, rfl⟩ := hw
  have he : bd _ n b = v := incl_injective _ _ ((bd_incl _ n b).symm.trans hbd)
  have smallFill : ∃ w ∈ smallChains (pairCover hs ht) (n+1), bd _ n w = v := by
    cases n with
    | zero =>
      obtain ⟨k, hk⟩ := (eventually_chain_small (pairCover hs ht) 1 b).exists
      exact ⟨_, hk, by rw [subdivision_boundary, he, subdivision_point]⟩
    | succ n =>
      exact exists_small_filling _ _ (he ▸ bd_bd _ n b) hv he
  obtain ⟨w, hw, hbd⟩ := smallFill
  have h : incl (s ∪ t) (n+1) w ∈ carried s (n+1) ⊔ carried t (n+1) :=
    small_pair_image hs ht (n+1) ▸ ⟨_, hw, rfl⟩
  obtain ⟨a, ha, b, hb, he⟩ := Submodule.mem_sup.mp h
  exact ⟨a, ha, b, hb, by rw [he]; exact (bd_incl ..).trans (congrArg _ hbd)⟩

end
end Submission.Lib.ModTwoRectangleHomology.ReducedChains
