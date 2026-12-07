-- Adapted from this LOT tree, o063/1f97b20 at 1f97b20, IndexTransport.lean.
-- Adapted from this LOT tree, o060/x0156 at bbc508c, IndexTransport.lean.
-- Adapted from this LOT tree, o058/x0147 at fa0fbc4, IndexTransport.lean.
-- Adapted from this LOT tree, o019/x0134, GalerkinIndex.lean.
import Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.IndexBands
import Submission.Obl.Weinstein__hessianSpectralWindows.SpectralWindows

/-! The relative negative index of reference spectral compressions computes
the window grading. Zero modes at the reference are counted according to
the original half-open window convention. -/

noncomputable section
namespace Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex

open Submission.Obl.Weinstein__hessianSpectralWindows
open DiscreteSpectral Module Set Filter
open scoped Topology RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private theorem rank_union {A : End ℝ V} (hA : A.IsSymmetric) (b : Resolution A)
    {J K : Set ℝ} (hd : Disjoint J K) [FiniteDimensional ℝ (band A J)]
    [FiniteDimensional ℝ (band A K)] :
    finrank ℝ (band A (J ∪ K)) = finrank ℝ (band A J) + finrank ℝ (band A K) := by
  have un : band A (J ∪ K) = band A J ⊔ band A K := by
    simp only [band, ← Submodule.span_union]
    congr 1
    ext v
    exact ⟨fun ⟨e, he, hv⟩ => he.elim (fun h => Or.inl ⟨e, h, hv⟩) (fun h => Or.inr ⟨e, h, hv⟩),
      fun h => h.elim (fun ⟨e, he, hv⟩ => ⟨e, Or.inl he, hv⟩) (fun ⟨e, he, hv⟩ => ⟨e, Or.inr he, hv⟩)⟩
  have dis : Disjoint (band A J) (band A K) := by
    apply Submodule.disjoint_def.mpr
    intro v hv hw
    have hz (i : b.Index) : ⟪b.vector i, v⟫ = 0 := by
      by_cases h : b.value i ∈ J
      · exact b.band_coefficient hA hw (disjoint_left.mp hd h)
      · exact b.band_coefficient hA hv h
    have e := (b.parseval v).tsum_eq
    simpa [hz] using e.symm
  have h := Submodule.finrank_sup_add_finrank_inf_eq (band A J) (band A K)
  rw [un]
  rw [dis.eq_bot, finrank_bot, add_zero] at h
  exact h

theorem split_interval {A : End ℝ V} (hA : A.IsSymmetric) (b : Resolution A)
    {x y z : ℝ} (hxy : x ≤ y) (hyz : y ≤ z) :
    finrank ℝ (band A (Ico x z)) = finrank ℝ (band A (Ico x y)) + finrank ℝ (band A (Ico y z)) := by
  let := finite_interval hA b x y
  let := finite_interval hA b y z
  rw [← Ico_union_Ico_eq_Ico hxy hyz]
  exact rank_union hA b Ico_disjoint_Ico_same

/-- Number of eigenvalues strictly below a threshold, with multiplicity.
This count is used only on a finite-dimensional compression. -/
def below [FiniteDimensional ℝ V] (A : End ℝ V) (w : ℝ) : ℤ := finrank ℝ (band A (Iio w))

theorem below_split [FiniteDimensional ℝ V] {A : End ℝ V} (hA : A.IsSymmetric)
    {x z : ℝ} (hxz : x ≤ z) :
    below A z = below A x + finrank ℝ (band A (Ico x z)) := by
  dsimp only [below]
  have dis : Disjoint (Iio x) (Ico x z) := disjoint_left.mpr fun _ h k => (not_lt_of_ge k.1) h
  rw [← Iio_union_Ico_eq_Iio hxz, rank_union hA (finite_resolution hA).some dis, Nat.cast_add]

private theorem eigen_lower {A : End ℝ V} {C : ℝ} (bound : ∀ v, ‖A v‖ ≤ C * ‖v‖)
    {e : ℝ} {v : V} (ne : v ≠ 0) (ev : A v = e • v) : -C ≤ e := by
  have h := bound v
  rw [ev, norm_smul, Real.norm_eq_abs] at h
  linarith only [le_of_mul_le_mul_right h (norm_pos_iff.mpr ne), neg_le_abs e]

private theorem below_eq_band [FiniteDimensional ℝ V] {A : End ℝ V} {C ℓ w : ℝ}
    (bound : ∀ v, ‖A v‖ ≤ C * ‖v‖) (hℓ : ℓ ≤ -C) :
    below A w = finrank ℝ (band A (Ico ℓ w)) := by
  apply congrArg (fun S : Submodule ℝ V => (finrank ℝ S : ℤ))
  apply le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
  · rintro v ⟨e, he, ev⟩
    by_cases hv : v = 0
    · rw [hv]; exact Submodule.zero_mem _
    · exact Submodule.subset_span ⟨e, ⟨hℓ.trans (eigen_lower bound hv ev), he⟩, ev⟩
  · rintro v ⟨e, he, ev⟩
    exact ⟨e, he.2, ev⟩

/-- The finite negative count stays constant when a bounded symmetric path preserves the cut. -/
theorem constant_below [FiniteDimensional ℝ V] {A : ℝ → End ℝ V}
    (symm : ∀ t, (A t).IsSymmetric) (cont : ContinuousDifference A)
    {x y w C : ℝ} (hxy : x ≤ y) (bound : ∀ t ∈ Icc x y, ∀ v, ‖A t v‖ ≤ C*‖v‖)
    (gap : ∀ t ∈ Icc x y, Gap (A t) w) : below (A x) w = below (A y) w := by
  let ℓ := min (-C) w - 1
  have hℓ : ℓ < -C := by dsimp [ℓ]; linarith only [min_le_left (-C) w]
  have hℓw : ℓ < w := by dsimp [ℓ]; linarith only [min_le_right (-C) w]
  let T := Icc x y
  let : PreconnectedSpace T := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  have hl (t : T) : Gap (A t) ℓ := by
    intro v hv
    by_contra hn
    exact hℓ.not_ge (eigen_lower (bound t t.property) hn hv)
  have h := constant_rank (A := fun t : T => A t) (fun t => symm t) (fun t => finite_resolution (symm t))
    (cont.comp continuous_subtype_val) hℓw (fun t => ⟨hl t, gap t t.property⟩)
    ⟨x, left_mem_Icc.mpr hxy⟩ ⟨y, right_mem_Icc.mpr hxy⟩
  rw [below_eq_band (bound x (left_mem_Icc.mpr hxy)) hℓ.le,
    below_eq_band (bound y (right_mem_Icc.mpr hxy)) hℓ.le, h]

variable (D : Reference V)

private theorem compress_bound {A : End ℝ V} {M : ℝ} (bound : ∀ v, ‖A v - D.op v‖ ≤ M * ‖v‖)
    (n : ℕ) (v : space D n) : ‖compress D n A v‖ ≤ (n + M) * ‖v‖ := by
  have h := D.resolution.band_upper D.symmetric (c := 0) (D := n) v.property
    (Nat.cast_nonneg n) (fun _ h => by rw [sub_zero]; exact h)
  simp only [zero_smul, sub_zero] at h
  have hb : ‖A v - D.op v‖ ≤ M * ‖v‖ := bound v
  have hd : ‖D.op v‖ ≤ n * ‖v‖ := h
  apply ((space D n).norm_orthogonalProjectionOnto_apply_le _).trans
  change ‖A v‖ ≤ _
  linarith only [norm_le_norm_sub_add (A v) (D.op v), hb, hd]

/-- One positive cut, larger than all prescribed widths, misses the spectrum
at each of finitely many nodes. Interior nodes can have arbitrary kernels. -/
private theorem common_cut {ι κ : Type*} [Finite ι] [Finite κ] (w : ι → ℝ)
    (A : κ → End ℝ V) (hs : ∀ k, (A k).IsSymmetric) (b : ∀ k, Resolution (A k)) :
    ∃ θ > (0 : ℝ), (∀ i, w i < θ) ∧ ∀ k, Gap (A k) θ := by
  classical
  obtain ⟨C, hC⟩ := (finite_range w).bddAbove
  let R := max 0 C + 2
  let bad (k : κ) := (b k).value '' {i | |(b k).value i| ≤ R}
  have hf : (⋃ k, bad k).Finite := finite_iUnion fun k => ((b k).finite R).image _
  obtain ⟨θ, ht, hg⟩ := (Ioo_infinite (show max 0 C < R by dsimp only [R]; linarith)).exists_notMem_finite hf
  have hθ : 0 < θ := (le_max_left ..).trans_lt ht.1
  refine ⟨θ, hθ, fun i => ((hC (mem_range_self i)).trans (le_max_right ..)).trans_lt ht.1, fun k => ?_⟩
  apply (b k).gap_of_value_ne (hs k)
  intro i he
  apply hg
  exact mem_iUnion.mpr ⟨k, i, by change |(b k).value i| ≤ R; rw [he, abs_of_pos hθ]; exact ht.2.le, he⟩

/-- A common positive terminal cut computes the grading even at a degenerate
endpoint. The full nonnegative terminal band corrects the shifted negative count. -/
theorem eventual_index_at_cut (A : ℝ → End ℝ V) (start : A 0 = D.op)
    (symm : ∀ t, (A t).IsSymmetric) (res : ∀ t, Nonempty (Resolution (A t)))
    (cont : ContinuousDifference A) {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ t ∈ Icc (0:ℝ) 1, ∀ v, ‖A t v - D.op v‖ ≤ M * ‖v‖)
    {y : ℝ} (hy : 0 ≤ y) (atCut : Gap (A 1) y)
    (P : SpectralWindows.Cover 0 1 (fun t w => 0 < w ∧ Gap (A t) w)) :
    ∀ᶠ n : ℕ in atTop, P.index (fun t w => finrank ℝ (band (A t) (Ico 0 w))) =
      below (compress D n D.op) 0 - below (compress D n (A 1)) y + finrank ℝ (band (A 1) (Ico 0 y)) := by
  classical
  let s := P.node
  let w := P.width
  have node (i) : s i ∈ Icc (0:ℝ) 1 :=
    ⟨P.first.symm.le.trans (P.mono (Fin.zero_le _)), (P.mono (Fin.le_last _)).trans P.last.le⟩
  have step (j : Fin P.n) := P.mono j.castSucc_le_succ
  have interval (j : Fin P.n) : Icc (s j.castSucc) (s j.succ) ⊆ Icc (0:ℝ) 1 :=
    Icc_subset_Icc (node _).1 (node _).2
  obtain ⟨θ, hθ, tall, nodeGap⟩ := common_cut (fun o : Option (Fin P.n) => o.elim y w) (fun i => A (s i))
    (fun i => symm (s i)) (fun i => (res (s i)).some)
  have large (i) : w i < θ := tall (some i)
  have hyθ : y < θ := tall none
  have h1 : Gap (A 1) θ := P.last ▸ nodeGap (Fin.last P.n)
  have terminal := eventually_band_rank D hM (bound 1 (by simp)) (symm 1) (res 1).some hyθ atCut h1
  have compare (j : Fin P.n) (i : Fin (P.n+1)) (hi : s i ∈ Icc (s j.castSucc) (s j.succ)) :=
    eventually_band_rank D hM (bound _ (node i)) (symm _) (res _).some (large j)
      (P.gaps j (s i) hi).2 (nodeGap i)
  have edge (j : Fin P.n) := eventually_gap_on D (K := Icc (s j.castSucc) (s j.succ)) isCompact_Icc
    cont (fun x _ => symm x) (fun x _ => res x)
    (fun _ hx => ⟨M, hM, bound _ (interval j hx)⟩) (fun t ht => (P.gaps j t ht).2)
  obtain ⟨m, hm⟩ := exists_nat_gt θ
  filter_upwards [eventually_ge_atTop m, terminal, eventually_all.mpr edge,
    eventually_all.mpr (fun j => compare j j.castSucc (left_mem_Icc.mpr (step j))),
    eventually_all.mpr (fun j => compare j j.succ (right_mem_Icc.mpr (step j)))]
    with n hn finalRank gaps left right
  let B (t : ℝ) := compress D n (A t)
  let b (t) := (res t).some
  let F (t : ℝ) := (finrank ℝ (band (A t) (Ico 0 θ)) : ℤ) - below (B t) θ
  have offset (i : Fin (P.n+1)) (j : Fin P.n) (hw : 0 < w j)
      (h : finrank ℝ (band (B (s i)) (Ico (w j) θ)) = finrank ℝ (band (A (s i)) (Ico (w j) θ))) :
      (finrank ℝ (band (A (s i)) (Ico 0 (w j))) : ℤ) = F (s i) + below (B (s i)) (w j) := by
    dsimp only [F]
    rw [split_interval (symm _) (b _) hw.le (large j).le, Nat.cast_add,
      below_split (symmetric_compress D _ (symm (s i))) (large j).le, h]
    abel
  have inc (j : Fin P.n) := constant_below (A := B) (fun t => symmetric_compress D n (symm t))
    (continuous_difference_compress D n cont) (step j)
    (fun t ht => compress_bound D (bound t (interval j ht)) n) (gaps j)
  have sum : P.index (fun t k => finrank ℝ (band (A t) (Ico 0 k))) =
      ∑ j : Fin P.n, (F (s j.succ) - F (s j.castSucc)) := by
    apply Finset.sum_congr rfl
    intro j _
    have hw := (P.gaps j _ (left_mem_Icc.mpr (step j))).1
    change (finrank ℝ (band (A (s j.succ)) (Ico 0 (w j))) : ℤ) -
      finrank ℝ (band (A (s j.castSucc)) (Ico 0 (w j))) = _
    rw [offset _ j hw (right j), offset _ j hw (left j), inc j]
    abel
  rw [sum, SpectralWindows.telescope (fun i => F (s i))]
  change F (P.node (Fin.last P.n)) - F (P.node 0) = _
  rw [P.first, P.last]
  have orig : finrank ℝ (band (B 0) (Ico 0 θ)) = finrank ℝ (band (A 0) (Ico 0 θ)) := by
    let Q (T : End ℝ V) := finrank ℝ (band (compress D n T) (Ico 0 θ)) = finrank ℝ (band T (Ico 0 θ))
    change Q (A 0)
    rw [start]
    apply reference_band_rank D
    intro e he
    rw [abs_of_nonneg he.1]
    exact he.2.le.trans (hm.le.trans (by exact_mod_cast hn))
  have endpoints (t : ℝ) (ht : finrank ℝ (band (B t) (Ico 0 θ)) = finrank ℝ (band (A t) (Ico 0 θ))) :
      F t = -below (B t) 0 := by
    dsimp only [F]
    rw [below_split (symmetric_compress D _ (symm t)) hθ.le, ht]
    abel
  rw [endpoints 0 orig]
  dsimp only [F]
  rw [split_interval (symm 1) (b 1) hy hyθ.le, Nat.cast_add,
    below_split (symmetric_compress D _ (symm 1)) hyθ.le, finalRank]
  dsimp only [B]
  rw [start]
  abel

/-- A finite-dimensional relative perturbation with constant less than one
cannot change the strict negative index at an invertible endpoint. -/
theorem below_zero_of_relative [FiniteDimensional ℝ V] {A B : End ℝ V}
    (hA : A.IsSymmetric) (hB : B.IsSymmetric) (gap : Gap A 0)
    (small : ∀ v, ‖B v - A v‖ ≤ ‖A v‖ / 2) : below A 0 = below B 0 := by
  let K := LinearMap.toContinuousLinearMap (B - A)
  let T (t : ℝ) := A + t • (B-A)
  have symm (t) : (T t).IsSymmetric := hA.add ((hB.sub hA).smul (rfl : (starRingEnd ℝ) t = t))
  have diff : ContinuousDifference T := by
    intro t ε hε
    let L := ‖K‖+1
    have hL : 0 < L := by dsimp [L]; positivity
    filter_upwards [Metric.ball_mem_nhds t (div_pos hε hL)] with s hs v
    have hd : |s-t| * L ≤ ε := (le_div_iff₀ hL).mp (Metric.mem_ball.mp hs).le
    have he : T s v - T t v = (s-t) • K v := by
      simp only [T, LinearMap.add_apply, LinearMap.smul_apply, sub_smul]
      abel
    rw [he, norm_smul, Real.norm_eq_abs]
    calc
      _ ≤ |s-t| * (L * ‖v‖) := mul_le_mul_of_nonneg_left
        ((K.le_opNorm v).trans (mul_le_mul_of_nonneg_right (by dsimp [L]; linarith) (norm_nonneg _))) (abs_nonneg _)
      _ ≤ ε * ‖v‖ := by rw [← mul_assoc]; gcongr
  have hnorm (t : ℝ) (ht : t ∈ Icc 0 1) (v : V) :
      ‖t • (K v)‖ ≤ ‖A v‖ / 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht.1]
    exact (mul_le_of_le_one_left (norm_nonneg _) ht.2).trans (small v)
  have hgap (t : ℝ) (ht : t ∈ Icc 0 1) : Gap (T t) 0 := by
    intro v hv
    change A v + t • K v = 0 • v at hv
    rw [zero_smul, add_eq_zero_iff_eq_neg] at hv
    have he : ‖A v‖ = ‖t • K v‖ := by rw [hv, norm_neg]
    apply gap
    rw [zero_smul, ← norm_eq_zero]
    linarith only [he, hnorm t ht v, norm_nonneg (A v)]
  let L := ‖LinearMap.toContinuousLinearMap A‖
  have bound (t : ℝ) (ht : t ∈ Icc 0 1) (v : V) : ‖T t v‖ ≤ (2*L) * ‖v‖ := by
    have h : ‖A v‖ ≤ L * ‖v‖ := (LinearMap.toContinuousLinearMap A).le_opNorm v
    have ht' : ‖T t v‖ ≤ ‖A v‖ + ‖t • K v‖ := norm_add_le _ _
    linarith only [ht', hnorm t ht v, h, norm_nonneg (A v)]
  simpa only [T, zero_smul, add_zero, one_smul, add_sub_cancel] using
    constant_below symm diff zero_le_one bound hgap

/-- Uniform control of the full reference graph norm by the compressed
endpoint equation at a gap. -/
theorem eventual_graph_inverse {A : End ℝ V} {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ v, ‖A v - D.op v‖ ≤ M*‖v‖) (hA : A.IsSymmetric)
    (b : Resolution A) (regular : Gap A 0) :
    ∃ C ≥ (1:ℝ), ∀ᶠ n : ℕ in atTop, ∀ v : space D n,
      ‖v‖ + ‖D.op v‖ ≤ C * ‖compress D n A v‖ := by
  obtain ⟨δ, hδ, near⟩ := eventually_gap_lower D hM bound hA b regular
  refine ⟨1 + (1+M)/δ, le_add_of_nonneg_right (by positivity), ?_⟩
  filter_upwards [near] with n hn v
  have h := hn v
  rw [zero_smul, sub_zero] at h
  have dif := norm_compress_difference D n D.op A v
  have dif' : ‖D.op v - (compress D n A v : V)‖ ≤ M * ‖v‖ := by
    rw [← compress_reference D n v]
    exact dif.trans ((norm_sub_rev _ _).le.trans (bound v))
  have hv : ‖D.op v‖ ≤ M * ‖v‖ + ‖compress D n A v‖ :=
    (norm_le_norm_sub_add (D.op v) (compress D n A v : V)).trans (add_le_add dif' le_rfl)
  have he : (1+M)*‖v‖ ≤ (1+M)/δ * ‖compress D n A v‖ := by
    have h₁ := mul_le_mul_of_nonneg_left h (show 0 ≤ (1+M)/δ by positivity)
    rwa [← mul_assoc, div_mul_cancel₀ _ hδ.ne'] at h₁
  linarith only [hv, he]

/-- One graph-norm tolerance works for symmetric perturbations of all large
Galerkin matrices. The admissible perturbation may vary with the cutoff. -/
theorem eventual_stable_index {A : End ℝ V} {M : ℝ} (hM : 0 ≤ M)
    (bound : ∀ v, ‖A v - D.op v‖ ≤ M*‖v‖) (hA : A.IsSymmetric)
    (b : Resolution A) (regular : Gap A 0) :
    ∃ δ > (0:ℝ), ∀ᶠ n : ℕ in atTop, ∀ B : End ℝ (space D n), B.IsSymmetric →
      (∀ v, ‖B v - compress D n A v‖ ≤ δ * (‖v‖ + ‖D.op v‖)) →
      below B 0 = below (compress D n A) 0 := by
  obtain ⟨C, hC, near⟩ := eventual_graph_inverse D hM bound hA b regular
  have hC₀ := zero_lt_one.trans_le hC
  refine ⟨1/(2*C), by positivity, ?_⟩
  filter_upwards [near] with n hn B hB pert
  symm
  apply below_zero_of_relative (symmetric_compress D n hA) hB
  · intro v hv
    have h := hn v
    rw [hv, zero_smul, norm_zero, mul_zero] at h
    exact norm_eq_zero.mp (le_antisymm (by linarith only [h, norm_nonneg (D.op v)]) (norm_nonneg _))
  · intro v
    apply (pert v).trans
    calc
      _ ≤ 1 / (2*C) * (C * ‖compress D n A v‖) := mul_le_mul_of_nonneg_left (hn v) (by positivity)
      _ = _ := by field_simp

end Submission.Obl.Weinstein__isolatedCoulombTrialBlocks.MorseIndex
