import Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces.ContinuousRoots

/-! # Lifting a family of symmetric rank-one matrices -/

namespace Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces

open Set Filter Topology Submission.Lib.TangentCircle
open scoped Manifold ContDiff

variable {X : Type*} [TopologicalSpace X]

private theorem exists_local_root {U : Set X} (hU : IsOpen U) {g : X → ℂ}
    (hg : ContinuousOn g U) {x : X} (hx : x ∈ U) (hn : g x ≠ 0) :
    ∃ (V : Set X) (a : X → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧ ContinuousOn a V ∧
      ∀ y ∈ V, a y ≠ 0 ∧ a y ^ 2 = g y := by
  let q (y : X) := g y / g x
  let V := U ∩ q ⁻¹' Complex.slitPlane
  have hq : ContinuousOn q U := hg.div_const _
  have hV : IsOpen V := hq.isOpen_inter_preimage hU Complex.isOpen_slitPlane
  refine ⟨V, fun y => (g x).sqrt * (q y).sqrt, hV, ⟨hx, ?_⟩, inter_subset_left, ?_, ?_⟩
  · simp [q, hn]
  · exact continuousOn_const.mul (Complex.continuousOn_sqrt.comp (hq.mono inter_subset_left)
      fun y hy => hy.2)
  · intro y hy
    have hsq : ((g x).sqrt * (q y).sqrt) ^ 2 = g y := by
      rw [mul_pow, complex_sqrt_sq, complex_sqrt_sq]
      dsimp [q]
      field_simp
    refine ⟨?_, hsq⟩
    intro he
    have hyz : g y = 0 := by simp [← hsq, he]
    exact Complex.slitPlane_ne_zero (hy.2 : q y ∈ _) (by simp [q, hyz])

private theorem exists_local_factor {κ : Type*} {U : Set X} (hU : IsOpen U)
    (W : κ → κ → X → ℂ) (hW : ∀ k l, ContinuousOn (W k l) U)
    (hm : ∀ y ∈ U, ∀ k l m, W k l y * W k m y = W k k y * W l m y)
    {x : X} (hx : x ∈ U) (k : κ) (hk : W k k x ≠ 0) :
    ∃ (V : Set X) (s : κ → X → ℂ), IsOpen V ∧ x ∈ V ∧ V ⊆ U ∧
      (∀ l, ContinuousOn (s l) V) ∧ (∀ y ∈ V, s k y ≠ 0) ∧
      ∀ y ∈ V, ∀ l m, s l y * s m y = W l m y := by
  obtain ⟨V, a, hVo, hxV, hVU, ha, hs⟩ := exists_local_root hU (hW k k) hx hk
  refine ⟨V, fun l y => W k l y / a y, hVo, hxV, hVU,
    fun l => ((hW k l).mono hVU).div ha (fun y hy => (hs y hy).1), ?_, ?_⟩
  · intro y hy
    change W k k y / a y ≠ 0
    rw [← (hs y hy).2]
    exact div_ne_zero (pow_ne_zero _ (hs y hy).1) (hs y hy).1
  · intro y hy l m
    rw [div_mul_div_comm, ← sq, div_eq_iff (pow_ne_zero _ (hs y hy).1),
      (hs y hy).2, hm y (hVU hy)]
    ring

variable {F K : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [TopologicalSpace K]
  [ChartedSpace K X] {J : ModelWithCorners ℝ F K}
variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
  [TopologicalSpace M] [ChartedSpace H M] {I : ModelWithCorners ℝ E H}

/-- Suppose the pulled-back changes act by scalar multiplication on local nonzero symmetric
rank-one matrices. Factoring each matrix as a column times its transpose gives a square root
on a refinement. -/
theorem hasSquareRootOver_of_rankOne [CompactSpace X] (c : CircleCocycle I M)
    {f : X → M} (hf : ContMDiff J I ∞ f) {ι κ : Type*} (U : ι → Set X)
    (hU : ∀ i, IsOpen (U i)) (hcover : ∀ x, ∃ i, x ∈ U i)
    (r : ι → Fin c.size) (hr : ∀ i, MapsTo f (U i) (c.baseSet (r i)))
    (W : ι → κ → κ → X → ℂ) (hW : ∀ i k l, ContinuousOn (W i k l) (U i))
    (hn : ∀ i, ∀ x ∈ U i, ∃ k, W i k k x ≠ 0)
    (hm : ∀ i, ∀ x ∈ U i, ∀ k l m, W i k l x * W i k m x = W i k k x * W i l m x)
    (ht : ∀ i j, ∀ x ∈ U i ∩ U j, ∀ l m,
      W j l m x = c.change (r i) (r j) (f x) * W i l m x) :
    c.HasSquareRootOver J f := by
  classical
  choose b hb using hcover
  choose k hk using fun x => hn (b x) x (hb x)
  choose V s hVo hxV hVU hs hsne hsW using fun x =>
    exists_local_factor (hU (b x)) (W (b x)) (hW (b x)) (hm (b x)) (hb x) (k x) (hk x)
  let h (i j x : X) := s j (k i) x / s i (k i) x
  let g (i j x : X) := c.change (r (b i)) (r (b j)) (f x)
  have eqn (i j x : X) (hx : x ∈ V i ∩ V j) (l m : κ) :
      s j l x * s j m x = g i j x * (s i l x * s i m x) := by
    rw [hsW _ _ hx.1, hsW _ _ hx.2]
    exact ht _ _ x ⟨hVU i hx.1, hVU j hx.2⟩ _ _
  have hsq (i j x : X) (hx : x ∈ V i ∩ V j) : h i j x ^ 2 = g i j x := by
    dsimp only [h]
    rw [div_pow, div_eq_iff (pow_ne_zero _ (hsne i x hx.1)), sq, sq]
    exact eqn i j x hx _ _
  have acts (i j x : X) (hx : x ∈ V i ∩ V j) (m : κ) :
      h i j x * s i m x = s j m x := by
    have hg : g i j x ≠ 0 := norm_ne_zero_iff.mp (by
      dsimp only [g]
      rw [c.norm_change _ _ _ ⟨hr _ (hVU i hx.1), hr _ (hVU j hx.2)⟩]
      exact one_ne_zero)
    have hk' : s j (k i) x ≠ 0 := fun he => hg (by simpa [h, he] using (hsq i j x hx).symm)
    apply mul_left_cancel₀ hk'
    calc
      s j (k i) x * (h i j x * s i m x) = (s j (k i) x * s j (k i) x) * s i m x / s i (k i) x := by
        unfold h; ring
      _ = g i j x * (s i (k i) x * s i m x) := by
        rw [eqn i j x hx]
        field_simp [hsne i x hx.1]
      _ = s j (k i) x * s j m x := (eqn i j x hx _ _).symm
  refine hasSquareRootOver_of_continuous c hf V hVo (fun x => ⟨x, hxV x⟩) (r ∘ b)
    (fun i _ hx => hr _ (hVU i hx)) h ?_ hsq ?_ ?_
  · intro i j
    exact ((hs j _).mono inter_subset_right).div ((hs i _).mono inter_subset_left)
      (fun x hx => hsne i x hx.1)
  · intro i x hx
    exact div_self (hsne i x hx)
  · intro i j k' x hx
    apply mul_right_cancel₀ (hsne i x hx.1.1)
    rw [mul_assoc, acts i j x hx.1, acts j k' x ⟨hx.1.2, hx.2⟩, acts i k' x ⟨hx.1.1, hx.2⟩]

end Submission.Obl.Weinstein__tangentCircleRootsOnSurfaces
