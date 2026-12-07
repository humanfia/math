import Submission.Lib.FloerContinuationData

/-! # From transported representative levels to a cubical comparison -/

noncomputable section

namespace Submission.Obl.Weinstein__regularizedCubicalContinuation

open Submission.Lib.FloerContinuationData Submission.Lib.FloerCubicalCover

private abbrev mass (α : Type) : (α →₀ ZMod 2) →ₗ[ZMod 2] ZMod 2 :=
  Finsupp.lsum (ZMod 2) fun _ => LinearMap.id

private theorem mass_mapDomain {α β : Type} (f : α → β) (w : α →₀ ZMod 2) :
    mass β (Finsupp.lmapDomain (ZMod 2) (ZMod 2) f w) = mass α w := by
  induction w using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => simp only [map_add, hx, hy]
  | single i c => simp [mass, Finsupp.lmapDomain_apply]

/-- It suffices to continue the level of each representative to the level of
some representative at the target. The induced maps on the free modules
preserve the sum of coefficients even when two labels have the same image.
In the cubical model of rank zero, evaluation at mode `i` detects every
nonzero homogeneous chain of degree `2*i`. -/
theorem comparison_of_representative_levels {Q : Type*} (i : ℤ)
    {S : Q → Set ℝ} {G : Q → Q → Set ℝ} {η : ℝ} (levels : Q → Set ℝ)
    (inhabited : ∀ q, (levels q).Nonempty)
    (spectral : ∀ q, levels q ⊆ Metric.thickening η (S q))
    (transport : ∀ p q, ∀ x ∈ levels p, ∃ y ∈ levels q, ∃ v ∈ G p q, y ≤ x + v + η) :
    CubicalComparison (2 * i) S G η := by
  classical
  let ι (q : Q) := ↥(levels q)
  have hnext (p q : Q) (x : ι p) : ∃ y : ι q, ∃ v ∈ G p q, (y : ℝ) ≤ x + v + η := by
    obtain ⟨y,hy,v,hv,h⟩ := transport p q x x.property
    exact ⟨⟨y,hy⟩,v,hv,h⟩
  choose next hcost using hnext
  let L (p q : Q) := Finsupp.lmapDomain (ZMod 2) (ZMod 2) (next p q)
  let B (q : Q) := LinearMap.ker (mass (ι q))
  let base (q : Q) : ι q := ⟨_, (inhabited q).choose_spec⟩
  refine ⟨0, boundary, ι, B, fun _ x => x.val, L, ?_, boundary_sq, ?_, ?_, ?_⟩
  · intro p z _
    simp
  · intro p q w hw
    change mass (ι q) (L p q w) = 0
    exact (mass_mapDomain _ _).trans hw
  · intro p q x y hy
    have : y = next p q x := by
      simpa [L, Finsupp.lmapDomain_apply] using hy
    subst y
    exact hcost p q x
  · intro z hz _
    let t (q : Q) := Finsupp.single (base q) (z .point i)
    have ht (q : Q) : mass (ι q) (t q) = z .point i := by simp [t, mass]
    refine ⟨t, ?_, ?_, fun q _ _ j _ => spectral q j.property⟩
    · intro q hq
      have hzero : z .point i = 0 := (ht q).symm.trans hq
      refine ⟨0, ?_⟩
      rw [map_zero]
      ext c j
      cases c with
      | point =>
        by_contra h
        have hn : z .point j ≠ 0 := fun he => h (by simp [he])
        have hdeg := hz .point j hn
        simp only [Cell.dim, Nat.cast_zero, zero_add] at hdeg
        have hj : j = i := by omega
        exact hn (hj ▸ hzero)
    · intro p q
      change mass (ι q) (L p q (t p) - t q) = 0
      rw [map_sub, mass_mapDomain, ht, ht, sub_self]

/-- A single compatible choice of action at each endpoint is a special case. -/
theorem comparison_of_actions {Q : Type*} (i : ℤ)
    {S : Q → Set ℝ} {G : Q → Q → Set ℝ} {η : ℝ} (A : Q → ℝ)
    (spectral : ∀ q, A q ∈ Metric.thickening η (S q))
    (transport : ∀ p q, ∃ v ∈ G p q, A q ≤ A p + v + η) :
    CubicalComparison (2 * i) S G η := by
  refine comparison_of_representative_levels i (fun q => {A q})
    (fun _ => Set.singleton_nonempty _) (fun q => Set.singleton_subset_iff.mpr (spectral q)) ?_
  intro p q x hx
  obtain rfl := Set.mem_singleton_iff.mp hx
  exact ⟨A q, rfl, transport p q⟩

end Submission.Obl.Weinstein__regularizedCubicalContinuation
