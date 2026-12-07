import Submission.Obl.Piccirillo__rectangularLinkOfGridReading.FinitePLCalculus
import Submission.Obl.Piccirillo__reducesOfPolygonalPictures.RealFrames

namespace Submission.Obl.Piccirillo__rectangularLinkOfGridReading

open LeanEval.KnotTheory Set AffineMap Metric
open Submission.Obl.Piccirillo__reducesOfPolygonalPictures
  (Vtx FrameBox cycleNext cycleNext_inj ends locations box_at)
open scoped NNReal

noncomputable section

private def ScalarPL (f : R3 → ℝ) := HasPieces f ∧ ∃ C : ℝ≥0, LipschitzWith C f

private theorem scalar_affine (A : R3 →ᵃ[ℝ] ℝ) : ScalarPL A :=
  ⟨pieces_affine A, A.lipschitzWith_of_finiteDimensional⟩

private theorem pieces_choice {f g h : R3 → ℝ} (hf : HasPieces f) (hg : HasPieces g)
    (hh : ∀ x, h x = f x ∨ h x = g x) : HasPieces h := by
  classical
  obtain ⟨F,hF⟩ := hf
  obtain ⟨G,hG⟩ := hg
  refine ⟨F ∪ G, fun x => ?_⟩
  rcases hh x with e | e
  · obtain ⟨A,ha,ea⟩ := hF x
    exact ⟨A,Finset.mem_union_left _ ha,e.trans ea⟩
  · obtain ⟨B,hb,eb⟩ := hG x
    exact ⟨B,Finset.mem_union_right _ hb,e.trans eb⟩

private theorem ScalarPL.max {f g : R3 → ℝ} (hf : ScalarPL f) (hg : ScalarPL g) :
    ScalarPL (fun x => max (f x) (g x)) := by
  obtain ⟨hp,C,hC⟩ := hf
  obtain ⟨hq,D,hD⟩ := hg
  exact ⟨pieces_choice hp hq (fun _ => max_choice ..), _, hC.max hD⟩

private theorem ScalarPL.min {f g : R3 → ℝ} (hf : ScalarPL f) (hg : ScalarPL g) :
    ScalarPL (fun x => min (f x) (g x)) := by
  obtain ⟨hp,C,hC⟩ := hf
  obtain ⟨hq,D,hD⟩ := hg
  exact ⟨pieces_choice hp hq (fun _ => min_choice ..), _, hC.min hD⟩

private theorem scalar_sup {ι : Type*} (S : Finset ι) (hn : S.Nonempty)
    {f : ι → R3 → ℝ} (h : ∀ i ∈ S, ScalarPL (f i)) :
    ScalarPL (fun x => S.sup' hn (fun i => f i x)) := by
  classical
  induction S using Finset.induction with
  | empty => simp at hn
  | insert i S hi ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simpa using h i (by simp)
    · simpa only [Finset.sup'_insert hs] using
        (h i (by simp)).max (ih hs (fun j hj => h j (by simp [hj])))

private theorem scalar_inf {ι : Type*} (S : Finset ι) (hn : S.Nonempty)
    {f : ι → R3 → ℝ} (h : ∀ i ∈ S, ScalarPL (f i)) :
    ScalarPL (fun x => S.inf' hn (fun i => f i x)) := by
  classical
  induction S using Finset.induction with
  | empty => simp at hn
  | insert i S hi ih =>
    rcases S.eq_empty_or_nonempty with rfl | hs
    · simpa using h i (by simp)
    · simpa only [Finset.inf'_insert hs] using
        (h i (by simp)).min (ih hs (fun j hj => h j (by simp [hj])))

private theorem seam {p q r : R3} (L : R3 →L[ℝ] ℝ) (h₁ : L p < L q) (h₂ : L q < L r)
    (u v w : ℝ) : ∃ A : R3 →ᵃ[ℝ] ℝ, u ≤ A p ∧ A q = v ∧ A r ≤ w := by
  let k := max ((u-v)/(L q - L p)) ((v-w)/(L r - L q))
  have hl := (div_le_iff₀ (sub_pos.mpr h₁)).mp (le_max_left _ _ :
    (u-v)/(L q-L p) ≤ k)
  have hr := (div_le_iff₀ (sub_pos.mpr h₂)).mp (le_max_right _ _ :
    (v-w)/(L r-L q) ≤ k)
  let A := const ℝ R3 v + k • (const ℝ R3 (L q) - L.toLinearMap.toAffineMap)
  refine ⟨A, ?_, ?_, ?_⟩
  · change u ≤ v + k*(L q-L p)
    linarith
  · change v + k*(L q-L q) = v
    ring
  · change v + k*(L q-L r) ≤ w
    linarith

variable {ι : Type} {m : ι → ℕ} [∀ i, NeZero (m i)]
variable (B : FrameBox m) (X : Vtx m → R3) (hX : ∀ i, X i ∈ B.U i)

include B hX in
private theorem guards {v : Vtx m → ℝ} (hv : ∀ j, v j ∈ Icc (0:ℝ) 1) (e f : Vtx m) :
    ∃ A : R3 →ᵃ[ℝ] ℝ, (∀ j ∈ ends e, v j ≤ A (X j)) ∧ (∀ j ∈ ends f, A (X j) ≤ v j) := by
  have rise (j : Vtx m) := B.rise j _ (hX j) _ (hX (cycleNext j))
  by_cases he : e = f
  · subst f
    let L := (B.H e).toLinearMap.toAffineMap
    let t := (L (X (cycleNext e)) - L (X e))⁻¹ • (L - const ℝ R3 (L (X e)))
    let A := (lineMap (v e) (v (cycleNext e))).comp t
    have hd : L (X (cycleNext e)) - L (X e) ≠ 0 := sub_ne_zero.mpr (rise e).1.ne'
    have heq (j) (hj : j ∈ ends e) : A (X j) = v j := by
      rcases hj with rfl | rfl <;> simp [A, t, hd, smul_eq_mul]
    exact ⟨A,fun j hj => (heq j hj).ge,fun j hj => (heq j hj).le⟩
  by_cases hn : cycleNext e = f
  · subst f
    obtain ⟨A,a,b,c⟩ := seam _ (rise e).2 (rise (cycleNext e)).1
      (v e) (v (cycleNext e)) (v (cycleNext (cycleNext e)))
    refine ⟨A, ?_, ?_⟩
    · rintro _ (rfl | rfl)
      exacts [a,b.ge]
    · rintro _ (rfl | rfl)
      exacts [b.le,c]
  by_cases hp : cycleNext f = e
  · subst e
    have a : (-B.H (cycleNext f)) (X (cycleNext (cycleNext f))) < (-B.H (cycleNext f)) (X (cycleNext f)) :=
      neg_lt_neg (rise _).1
    have b : (-B.H (cycleNext f)) (X (cycleNext f)) < (-B.H (cycleNext f)) (X f) :=
      neg_lt_neg (rise f).2
    obtain ⟨A,ha,hb,hc⟩ := seam _ a b (v (cycleNext (cycleNext f))) (v (cycleNext f)) (v f)
    refine ⟨A, ?_, ?_⟩
    · rintro _ (rfl | rfl)
      exacts [hb.ge,ha]
    · rintro _ (rfl | rfl)
      exacts [hc,hb.le]
  have hdj : Disjoint (ends e) (ends f) := by
    apply Set.disjoint_left.mpr
    rintro _ (rfl | rfl) (h | h)
    exacts [he h, hp h.symm, hn h, he (cycleNext_inj h)]
  obtain ⟨L,hl⟩ := B.apart e f hdj
  let s := max (L (X e)) (L (X (cycleNext e)))
  let t := min (L (X f)) (L (X (cycleNext f)))
  have hL (i) (hi : i ∈ ends e) (j) (hj : j ∈ ends f) : L (X i) < L (X j) := hl i hi j hj _ (hX i) _ (hX j)
  have hst : s < t := by
    simp only [s,t,max_lt_iff,lt_min_iff]
    exact ⟨⟨hL _ (by simp [ends]) _ (by simp [ends]), hL _ (by simp [ends]) _ (by simp [ends])⟩,
      ⟨hL _ (by simp [ends]) _ (by simp [ends]), hL _ (by simp [ends]) _ (by simp [ends])⟩⟩
  let A := (t-s)⁻¹ • (const ℝ R3 t - L.toLinearMap.toAffineMap)
  refine ⟨A, fun j hj => (hv j).2.trans ?_, fun j hj => le_trans ?_ (hv j).1⟩
  · have h : L (X j) ≤ s := by rcases hj with rfl | rfl; exacts [le_max_left ..,le_max_right ..]
    change 1 ≤ (t-s)⁻¹ * (t-L (X j))
    rw [← div_eq_inv_mul, le_div_iff₀ (sub_pos.mpr hst)]
    linarith
  · have h : t ≤ L (X j) := by rcases hj with rfl | rfl; exacts [min_le_left ..,min_le_right ..]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr (sub_nonneg.mpr hst.le)) (sub_nonpos.mpr h)

private theorem lineMap_mono {b c d e : ℝ} (h : b ≤ c) (h' : d ≤ e) {u : ℝ} (hu : u ∈ Icc 0 1) :
    lineMap b d u ≤ lineMap c e u := by
  simp only [lineMap_apply_module, smul_eq_mul]
  gcongr
  · exact sub_nonneg.mpr hu.2
  · exact hu.1

include B hX in
private theorem rawWeight [Fintype ι] [Nonempty (Vtx m)] {v : Vtx m → ℝ} (hv : ∀ j, v j ∈ Icc (0:ℝ) 1) :
    ∃ f : R3 → ℝ, ScalarPL f ∧ ∀ e (u : ℝ), u ∈ Icc 0 1 →
      f (lineMap (X e) (X (cycleNext e)) u) = lineMap (v e) (v (cycleNext e)) u := by
  classical
  choose A hleft hright using guards B X hX hv
  let S : Finset (Vtx m) := Finset.univ
  have hs : S.Nonempty := Finset.univ_nonempty
  let f (x : R3) := S.sup' hs (fun e => S.inf' hs (fun j => A e j x))
  refine ⟨f,scalar_sup S hs (fun e _ => scalar_inf S hs (fun j _ => scalar_affine _)),?_⟩
  intro e u hu
  have leL (i) : A i e (lineMap (X e) (X (cycleNext e)) u) ≤ lineMap (v e) (v (cycleNext e)) u := by
    rw [AffineMap.apply_lineMap]
    exact lineMap_mono (hright i e _ (by simp [ends])) (hright i e _ (by simp [ends])) hu
  have leR (j) : lineMap (v e) (v (cycleNext e)) u ≤ A e j (lineMap (X e) (X (cycleNext e)) u) := by
    rw [AffineMap.apply_lineMap]
    exact lineMap_mono (hleft e j _ (by simp [ends])) (hleft e j _ (by simp [ends])) hu
  exact le_antisymm (Finset.sup'_le hs _ (fun i _ => (Finset.inf'_le _ (Finset.mem_univ e)).trans (leL i)))
    ((Finset.le_inf' hs _ (fun j _ => leR j)).trans (Finset.le_sup' (fun i => S.inf' hs (fun j => A i j (lineMap (X e) (X (cycleNext e)) u))) (Finset.mem_univ e)))

private def coordForm (i : Fin 3) : R3 →ᵃ[ℝ] ℝ := (PiLp.proj 2 (𝕜 := ℝ) _ i).toLinearMap.toAffineMap

include B hX in
/-- Affine data on the vertices give a compactly supported Lipschitz piecewise affine
function, with linear interpolation on each edge. -/
theorem edgeWeight [Fintype ι] [Nonempty (Vtx m)] {v : Vtx m → ℝ} (hv : ∀ j, v j ∈ Icc (0:ℝ) 1) :
    ∃ (w : R3 → ℝ) (K : Set R3) (C : ℝ≥0), HasPieces w ∧ IsCompact K ∧
      EqOn w 0 Kᶜ ∧ LipschitzWith C w ∧ ∀ e (u : ℝ), u ∈ Icc 0 1 →
        w (lineMap (X e) (X (cycleNext e)) u) = lineMap (v e) (v (cycleNext e)) u := by
  classical
  obtain ⟨f,hf,he⟩ := rawWeight B X hX hv
  let d := EuclideanSpace.equiv (Fin 3) ℝ
  obtain ⟨R,hR⟩ := (finite_range X).isCompact.exists_bound_of_continuousOn d.continuous.continuousOn
  let K := d ⁻¹' closedBall 0 (R+1)
  let S : Finset (Fin 3 × Bool) := Finset.univ
  have hs : S.Nonempty := Finset.univ_nonempty
  let A (p : Fin 3 × Bool) : R3 →ᵃ[ℝ] ℝ := const ℝ R3 (R+1) +
    (if p.2 then coordForm p.1 else -(coordForm p.1))
  let cap (x : R3) := S.inf' hs (fun i => A i x)
  have hc : ScalarPL cap := scalar_inf S hs (fun i _ => scalar_affine _)
  have hzero := scalar_affine (const ℝ R3 (0:ℝ))
  obtain ⟨hw,C,hC⟩ := hzero.max (hf.min hc)
  let w (x : R3) := max 0 (min (f x) (cap x))
  refine ⟨w,K,C,hw,d.toHomeomorph.isCompact_preimage.mpr (isCompact_closedBall ..),?_,hC,?_⟩
  · intro x hx
    apply max_eq_left
    apply le_trans (min_le_right ..)
    by_contra! ht
    apply hx
    change dist (d x) 0 ≤ R+1
    rw [dist_zero_right, pi_norm_le_iff_of_nonempty]
    intro i
    have h₁ := ht.le.trans (Finset.inf'_le (fun i => A i x) (Finset.mem_univ (i,false)))
    have h₂ := ht.le.trans (Finset.inf'_le (fun i => A i x) (Finset.mem_univ (i,true)))
    change 0 ≤ R+1 + -(x i) at h₁
    change 0 ≤ R+1 + x i at h₂
    exact abs_le.mpr ⟨by change -(R+1) ≤ x i; linarith, by change x i ≤ R+1; linarith⟩
  · intro e u hu
    have lower (i) (j) : 1 ≤ A i (X j) := by
      have h := ((pi_norm_le_iff_of_nonempty _).mp (hR (X j) (mem_range_self j)) i.1)
      change |X j i.1| ≤ R at h
      obtain ⟨hl,hh⟩ := abs_le.mp h
      rcases i with ⟨i,b⟩
      cases b
      · change 1 ≤ R+1 + -(X j i)
        linarith
      · change 1 ≤ R+1 + X j i
        linarith
    have hcap : 1 ≤ cap (lineMap (X e) (X (cycleNext e)) u) := Finset.le_inf' hs _ (by
      intro i _
      rw [AffineMap.apply_lineMap]
      exact (convex_Ici (1:ℝ) (𝕜 := ℝ)).lineMap_mem (lower i _) (lower i _) hu)
    have hval := (convex_Icc (0:ℝ) 1 (𝕜 := ℝ)).lineMap_mem (hv e) (hv (cycleNext e)) hu
    exact show max 0 (min (f _) _) = _ by rw [he _ _ hu, min_eq_left (hval.2.trans hcap), max_eq_right hval.1]

end

end Submission.Obl.Piccirillo__rectangularLinkOfGridReading
