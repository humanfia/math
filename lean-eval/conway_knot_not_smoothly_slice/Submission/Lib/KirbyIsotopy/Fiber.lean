import Submission.Lib.KirbyIsotopy.Stretch
import ChallengeDeps

namespace Submission.Lib.KirbyIsotopy

open Set Function Filter Metric LeanEval.KnotTheory
open scoped Topology

variable {Y : Type*} [MetricSpace Y]

/-- Clearance from a closed obstacle along each vertical segment. It is positive on
every fiber where the entire segment is clear. At an obstacle on the same fiber,
its value bounds below the distance to every point of the segment. -/
private theorem exists_clearance {A : Set (Y × ℝ)} (hA : IsClosed A)
    {h : Y → ℝ} (hh : Continuous h) (h0 : ∀ y, 0 ≤ h y) :
    ∃ r : Y → ℝ, Continuous r ∧ (∀ y, 0 ≤ r y) ∧
      (∀ y, (∀ s ∈ Icc 0 (h y), (y,s) ∉ A) → 0 < r y) ∧
      ∀ y z, (y,z) ∈ A → ∀ s ∈ Icc 0 (h y), r y ≤ |z-s| := by
  let F (p : (Y × ℝ) × unitInterval) : Y × ℝ := (p.1.1, p.1.2 + p.2.val * h p.1.1)
  have hF : Continuous F := by dsimp [F]; fun_prop
  let B := Prod.fst '' (F ⁻¹' A) ∪ (univ ×ˢ {(1 : ℝ)})
  have hB : IsClosed B := (isClosedMap_fst_of_compactSpace _ (hA.preimage hF)).union
    (isClosed_univ.prod isClosed_singleton)
  have hBn (y : Y) : B.Nonempty := ⟨(y,1), Or.inr ⟨mem_univ _, rfl⟩⟩
  refine ⟨fun y => infDist (y,0) B, (continuous_infDist_pt B).comp
    (continuous_id.prodMk continuous_const), fun _ => infDist_nonneg, ?_, ?_⟩
  · intro y hfree
    apply (hB.notMem_iff_infDist_pos (hBn y)).mp
    rintro (⟨⟨⟨w,z⟩,t⟩, ht, eq⟩ | hv)
    · change (w,z) = (y,0) at eq
      cases eq
      exact hfree (t.val * h y) ⟨mul_nonneg t.2.1 (h0 y),
        mul_le_of_le_one_left (h0 y) t.2.2⟩ (by simpa [F] using ht)
    · exact zero_ne_one hv.2
  · intro y z hz s hs
    obtain ⟨t,ht,he⟩ : ∃ t ∈ Icc (0 : ℝ) 1, t * h y = s := by
      rcases (h0 y).eq_or_lt with hy | hy
      · refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
        linarith [hs.1,hs.2]
      · exact ⟨s / h y, ⟨div_nonneg hs.1 hy.le, (div_le_one hy).mpr hs.2⟩, div_mul_cancel₀ s hy.ne'⟩
    have hm : (y, z-s) ∈ B := Or.inl ⟨((y,z-s),⟨t,ht⟩), by simpa [F, he] using hz, rfl⟩
    simpa [Prod.dist_eq, Real.dist_eq, abs_sub_comm s z] using infDist_le_dist_of_mem (x := (y,(0 : ℝ))) hm

/-- Extend the prescribed height over a closed part of the base. The extension vanishes
when the available vertical clearance vanishes. -/
private theorem taper_height {B : Set Y} (hB : IsClosed B) (hne : B.Nonempty)
    {h r : Y → ℝ} (hh : Continuous h) (hr : Continuous r)
    (h0 : ∀ y, 0 ≤ h y) (r0 : ∀ y, 0 ≤ r y)
    (hpos : ∀ y ∈ B, 0 < h y → 0 < r y) :
    ∃ m : Y → ℝ, Continuous m ∧ (∀ y, m y ∈ Icc 0 (h y)) ∧
      EqOn m h B ∧ ∀ y, r y = 0 → m y = 0 := by
  let d (y : Y) := infDist y B
  let m (y : Y) := h y * (r y / (r y + d y))
  have hd : Continuous d := continuous_infDist_pt B
  have hd0 (y : Y) : 0 ≤ d y := infDist_nonneg
  have hm (y : Y) : m y ∈ Icc 0 (h y) :=
    ⟨mul_nonneg (h0 _) (div_nonneg (r0 _) (add_nonneg (r0 _) (hd0 _))),
     mul_le_of_le_one_right (h0 _) (div_le_one_of_le₀ (le_add_of_nonneg_right (hd0 _))
       (add_nonneg (r0 _) (hd0 _)))⟩
  refine ⟨m, continuous_iff_continuousAt.mpr fun y => ?_, hm, ?_, ?_⟩
  · by_cases den : r y + d y = 0
    · have hdy : d y = 0 := by linarith [r0 y, hd0 y]
      have hry : r y = 0 := by linarith
      have hy : y ∈ B := by
        by_contra hy
        exact (hB.notMem_iff_infDist_pos hne |>.mp hy).ne' hdy
      have hhy : h y = 0 := le_antisymm (le_of_not_gt fun ht => (hpos y hy ht).ne' hry) (h0 y)
      have hmy := le_antisymm ((hm y).2.trans hhy.le) (hm y).1
      change Tendsto m (𝓝 y) (𝓝 (m y))
      rw [hmy]
      apply squeeze_zero (fun w => (hm w).1) (fun w => (hm w).2)
      simpa only [hhy] using (hh.continuousAt (x := y)).tendsto
    · exact hh.continuousAt.mul (hr.continuousAt.div (hr.add hd).continuousAt den)
  · intro y hy
    have he : d y = 0 := infDist_zero_of_mem hy
    rcases (h0 y).eq_or_lt with hz | hp
    · simp [m, ← hz]
    · simp [m, he, (hpos y hy hp).ne']
  · intro y hy
    simp [m, hy]

/-- Move a closed set of points from height zero to a prescribed nonnegative
height in product coordinates. Each active vertical segment must miss the
closed obstacle. Other fibers can intersect the obstacle arbitrarily. -/
theorem graph_isotopy (e : R3 ≃ₜ (Y × ℝ)) {B : Set Y} (hB : IsClosed B) (hne : B.Nonempty)
    {A : Set (Y × ℝ)} (hA : IsClosed A) {h : Y → ℝ} (hh : Continuous h) (h0 : ∀ y, 0 ≤ h y)
    (hfree : ∀ y ∈ B, 0 < h y → ∀ s ∈ Icc 0 (h y), (y,s) ∉ A) :
    ∃ Φ : TopAmbientIsotopy,
      (∀ y ∈ B, Φ.H 1 (e.symm (y,0)) = e.symm (y,h y)) ∧
      ∀ t x, e x ∈ A → Φ.H t x = x := by
  obtain ⟨r, hr, hr0, rpos, hgap⟩ := exists_clearance hA hh h0
  obtain ⟨m, hm, hmI, hmb, hm0⟩ := taper_height hB hne hh hr h0 hr0
    (fun y hy hp => rpos y (hfree y hy hp))
  let l (y : Y) := -r y / 2
  let u (y : Y) := h y + r y / 2
  let k (t : ℝ) := max 0 (min t 1)
  let d (t : ℝ) (y : Y) := k t * m y
  have hkc : Continuous k := continuous_const.max (continuous_id.min continuous_const)
  have hk (t : ℝ) : k t ∈ Icc 0 1 := ⟨le_max_left .., max_le zero_le_one (min_le_right ..)⟩
  have hd (t : ℝ) (y : Y) : d t y ∈ Icc 0 (h y) :=
    ⟨mul_nonneg (hk t).1 (hmI y).1, (mul_le_of_le_one_left (hmI y).1 (hk t).2).trans (hmI y).2⟩
  have hI {t : ℝ} {y : Y} (hy : d t y ≠ 0) :
      (0 : ℝ) ∈ Ioo (l y) (u y) ∧ d t y ∈ Ioo (l y) (u y) := by
    have hrp : 0 < r y := (hr0 y).lt_of_ne fun he => hy (by simp [d, hm0 y he.symm])
    dsimp [l,u]
    constructor <;> constructor <;> linarith [(hd t y).1,(hd t y).2]
  let f (t : ℝ) (p : Y × ℝ) := (p.1, stretch (l p.1) (u p.1) 0 (d t p.1) p.2)
  let g (t : ℝ) (p : Y × ℝ) := (p.1, stretch (l p.1) (u p.1) (d t p.1) 0 p.2)
  have hL : Continuous (fun p : ℝ × (Y × ℝ) => l p.2.1) := by dsimp [l]; fun_prop
  have hU : Continuous (fun p : ℝ × (Y × ℝ) => u p.2.1) := by dsimp [u]; fun_prop
  have hD : Continuous (fun p : ℝ × (Y × ℝ) => d p.1 p.2.1) := by dsimp [d]; fun_prop
  have cf : Continuous (uncurry f) := (continuous_fst.comp continuous_snd).prodMk
    (continuous_stretch hL hU continuous_const hD (continuous_snd.comp continuous_snd)
      (fun _ hz => (hI (Ne.symm hz)).1))
  have cg : Continuous (uncurry g) := (continuous_fst.comp continuous_snd).prodMk
    (continuous_stretch hL hU hD continuous_const (continuous_snd.comp continuous_snd)
      (fun _ hz => (hI hz).2))
  let Φ : TopAmbientIsotopy := {
    H := fun t x => e.symm (f t (e x))
    Hinv := fun t x => e.symm (g t (e x))
    continuous := e.symm.continuous.comp (cf.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
    continuous_inv := e.symm.continuous.comp (cg.comp (continuous_fst.prodMk (e.continuous.comp continuous_snd)))
    inv_left := by
      intro t x
      simp only [Homeomorph.apply_symm_apply]
      conv_rhs => rw [← e.symm_apply_apply x]
      apply congrArg e.symm
      refine Prod.ext rfl ?_
      by_cases hz : d t (e x).1 = 0
      · simp [f,g,hz,stretch_same]
      · exact stretch_inverse (hI hz).1 (hI hz).2 _
    inv_right := by
      intro t x
      simp only [Homeomorph.apply_symm_apply]
      conv_rhs => rw [← e.symm_apply_apply x]
      apply congrArg e.symm
      refine Prod.ext rfl ?_
      by_cases hz : d t (e x).1 = 0
      · simp [f,g,hz,stretch_same]
      · exact stretch_inverse (hI hz).2 (hI hz).1 _
    start := by funext x; simp [f,d,k,stretch_same] }
  refine ⟨Φ, ?_, ?_⟩
  · intro y hy
    change e.symm (f 1 (e (e.symm (y,0)))) = _
    rw [e.apply_symm_apply]
    have h1 : d 1 y = h y := by simp [d,k,hmb hy]
    apply congrArg e.symm
    refine Prod.ext rfl ?_
    change stretch (l y) (u y) 0 (d 1 y) 0 = h y
    by_cases hz : d 1 y = 0
    · rw [hz, stretch_same, ← h1, hz]
    · rw [stretch_center (hI hz).1.1 (hI hz).1.2, h1]
  · intro t x hx
    change e.symm (f t (e x)) = x
    conv_rhs => rw [← e.symm_apply_apply x]
    apply congrArg e.symm
    refine Prod.ext rfl ?_
    set y := (e x).1
    set z := (e x).2
    change stretch (l y) (u y) 0 (d t y) z = z
    by_cases hz : d t y = 0
    · rw [hz,stretch_same]
    have hbot := (hI hz).1.1
    have htop := (hI hz).1.2
    have hrp : 0 < r y := by dsimp [l] at hbot; linarith
    rcases le_total z 0 with hb | hb
    · have he := hgap y z hx 0 ⟨le_rfl,h0 y⟩
      rw [sub_zero, abs_of_nonpos hb] at he
      exact stretch_below hbot (by dsimp [l]; linarith)
    rcases le_total (h y) z with hu | hu
    · have he := hgap y z hx (h y) ⟨h0 y,le_rfl⟩
      rw [abs_of_nonneg (sub_nonneg.mpr hu)] at he
      exact stretch_above htop (by dsimp [u]; linarith)
    · have he := hgap y z hx z ⟨hb,hu⟩
      rw [sub_self,abs_zero] at he
      exact (hrp.not_ge he).elim

end Submission.Lib.KirbyIsotopy
