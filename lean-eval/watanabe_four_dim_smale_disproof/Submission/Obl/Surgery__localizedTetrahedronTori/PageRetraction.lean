import Submission.Obl.Surgery__localizedTetrahedronTori.CoreSpheres
import Submission.Obl.Configuration__existsClutchingPropagator.LocalAngular

/-! A normal retraction on the product of two complete page bodies. One
may fill every hole other than the shared edge during this homotopy. -/

namespace Submission.Obl.Surgery__localizedTetrahedronTori
namespace PageRetraction

open Submission.Lib.TetrahedronIntegral LinkedSpines PageRadial PageHeights PageLimits CoreSpheres
open NormedSpace Metric Filter
open scoped ContDiff Topology

noncomputable section

def normal (b : Bool) (c x : E) : E := keep b (x-c)
def direction (b : Bool) (c x : E) : E := NormedSpace.normalize (normal b c x)
def mix (t : ℝ) (x y : E) : E := (1-t) • x + t • y

theorem smooth_normal (b : Bool) (c : E) : ContDiff ℝ ∞ (normal b c) :=
  (proj b).contDiff.comp (contDiff_id.sub contDiff_const)

theorem smooth_direction {b : Bool} {c x : E} (h : normal b c x ≠ 0) :
    ContDiffAt ℝ ∞ (direction b c) x :=
  (Submission.Obl.Configuration__existsClutchingPropagator.smooth_normalize h).comp x
    (smooth_normal b c).contDiffAt

theorem keep_normal (b : Bool) (c x : E) : keep b (normal b c x) = normal b c x := by
  ext k; fin_cases k <;> cases b <;> simp [normal,keep,pt]

theorem direction_shell (b : Bool) (c x : E) (h : normal b c x ≠ 0) :
    direction b c x ∈ shell b := by
  exact ⟨by rw [direction,NormedSpace.normalize,keep_smul,keep_normal],norm_normalize h⟩

theorem smooth_mix : ContDiff ℝ ∞ (fun z : ℝ × E × E ↦ mix z.1 z.2.1 z.2.2) := by
  unfold mix
  fun_prop

def shrink (b : Bool) (c : E) (t : ℝ) (x : E) : E :=
  mix t x (c+(1/8:ℝ) • direction b c x)

theorem smooth_shrink {b : Bool} {c : E} {z : ℝ × E} (h : normal b c z.2 ≠ 0) :
    ContDiffAt ℝ ∞ (shrink b c).uncurry z := by
  change ContDiffAt ℝ ∞ (fun w : ℝ × E ↦ (1-w.1) • w.2+w.1 • (c+(1/8:ℝ) • direction b c w.2)) z
  exact ((contDiffAt_const.sub contDiffAt_fst).smul contDiffAt_snd).add (contDiffAt_fst.smul
    (contDiffAt_const.add (((smooth_direction h).comp z contDiffAt_snd).const_smul _)))

theorem shrink_clear {b : Bool} {c x : E} {t : ℝ} (ht : t ∈ Set.Icc 0 1) (hx : normal b c x ≠ 0) :
    normal b c (shrink b c t x) ≠ 0 := by
  let q := normal b c x
  let z := direction b c x
  have hm : shrink b c t x - c = (1-t) • (x-c) + (t*(1/8:ℝ)) • z := by
    dsimp only [shrink,mix,z]
    module
  have he : normal b c (shrink b c t x) = ((1-t)+t*(1/8:ℝ)*‖q‖⁻¹) • q := by
    change proj b (shrink b c t x - c) = _
    rw [hm,map_add,map_smul,map_smul]
    have hz : proj b z = ‖q‖⁻¹ • q := (direction_shell b c x hx).1
    rw [hz,smul_smul,add_smul]
    rfl
  rw [he]
  apply smul_ne_zero _ hx
  suffices 0 < (1-t)+t*(1/8:ℝ)*‖q‖⁻¹ from this.ne'
  have hn := inv_pos.mpr (norm_pos_iff.mpr hx)
  rcases ht.1.eq_or_lt with h | h
  · subst t; norm_num
  · exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr ht.2) (mul_pos (mul_pos h (by norm_num)) hn)

def swept (b : Bool) (c : E) (K : Set E) : Set E :=
  ((shrink b c).uncurry '' (Set.Icc (0:ℝ) 1 ×ˢ K)) ∪ smallShell c b

theorem swept_compact {b : Bool} {c : E} {K : Set E} (hK : IsCompact K)
    (hk : ∀ x ∈ K, normal b c x ≠ 0) : IsCompact (swept b c K) :=
  ((isCompact_Icc.prod hK).image_of_continuousOn (fun z hz ↦
    (smooth_shrink (hk z.2 hz.2)).continuousAt.continuousWithinAt)).union (compact_smallShell ..)

theorem swept_clear {b : Bool} {c : E} {K : Set E}
    (hk : ∀ x ∈ K, normal b c x ≠ 0) {y : E} (hy : y ∈ swept b c K) : normal b c y ≠ 0 := by
  rcases hy with ⟨z,hz,rfl⟩ | hy
  · exact shrink_clear hz.1 (hk z.2 hz.2)
  · exact smallShell_clear hy

def fillExcept (l : Leaf) (m : Leaf) : Bool := decide (m ≠ l)

theorem only_edge : ∀ l m : Leaf, owner l = owner m → owner (other l) = owner (other m) → l = m := by decide

theorem other_other (l : Leaf) : other (other l) = l := by rcases l with ⟨b,e⟩; cases b <;> rfl

theorem compatible (l : Leaf) :
    DrilledPages.compatible (owner l) (owner (other l)) (fillExcept l) (fillExcept (other l)) := by
  intro m h h'
  rw [only_edge m l h h']
  simp [fillExcept]

theorem swept_allowed (i : Fin 4) (c : Centers) (j : Fin 3) {K : Set E}
    (hk : ∀ x ∈ K, normal (leaf i j).1 (c j) x ≠ 0) :
    swept (leaf i j).1 (c j) K ⊆ allowed i c (fillExcept (leaf i j)) := by
  intro y hy k hk'
  have h : leaf i k = leaf i j := by simpa [fillExcept] using hk'
  have hkj : k = j := by
    have hinj : ∀ i : Fin 4, Function.Injective (leaf i) := by decide
    exact hinj i h
  subst k
  exact swept_clear hk hy

/-- A common embedding scale keeps the swept complete pages apart before
they are straightened to the round pair. -/
theorem eventually_swept {i i' : Fin 4} {j j' : Fin 3}
    (hopp : leaf i' j' = other (leaf i j)) (c c' : Centers)
    (hc : ∀ k, c k 0 = k.val) (hc' : ∀ k, c' k 0 = k.val)
    {K L : Set E} (hK : IsCompact K) (hL : IsCompact L)
    (hk : ∀ x ∈ K, normal (leaf i j).1 (c j) x ≠ 0)
    (hl : ∀ y ∈ L, normal (leaf i' j').1 (c' j') y ≠ 0) :
    ∀ᶠ n in atTop, Disjoint ((chart i c (rate_pos n)).chart '' swept (leaf i j).1 (c j) K)
      ((chart i' c' (rate_pos n)).chart '' swept (leaf i' j').1 (c' j') L) := by
  let A := leaf i j
  have h1 : owner A = i := owner_leaf i j
  have h2 : owner (other A) = i' := hopp ▸ owner_leaf i' j'
  have hne : i ≠ i' := by
    have hn : ∀ m : Leaf, owner m ≠ owner (other m) := by decide
    simpa only [h1,h2] using hn A
  have hfg := compatible A
  rw [h1,h2,← hopp] at hfg
  obtain ⟨U,V,hU,hV,hU',hV',hd⟩ := normal_separation (compact_spine i _).isClosed (compact_spine i' _).isClosed
    (disjoint_spines hne hfg)
  filter_upwards [eventually_subset i c hc _ (swept_compact hK hk) (swept_allowed i c j hk) hU hU',
    eventually_subset i' c' hc' _ (swept_compact hL hl) (swept_allowed i' c' j' hl) hV hV'] with n h h'
  exact hd.mono h h'

end
end PageRetraction
end Submission.Obl.Surgery__localizedTetrahedronTori
