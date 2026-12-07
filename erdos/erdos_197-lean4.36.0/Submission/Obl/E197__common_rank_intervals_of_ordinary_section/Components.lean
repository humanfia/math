import Submission.Lib.OrdinaryBandDisintegration
import Submission.Lib.ResidueMeans

namespace Submission.Obl.E197__common_rank_intervals_of_ordinary_section

open Submission.Lib.RankedDilation Submission.Lib.OrdinaryRankSections
open Submission.Lib.RankComponents Submission.Lib.ResidueMeans
open Submission.Lib.OrdinaryBandDisintegration
open Set MeasureTheory ProbabilityTheory Filter

noncomputable section

private theorem ranked_overlap {p : RankSection} {c : Bool} {v w : ℝ} {I J K : Set ℝ}
    (hp : Present p c K) (hI : K ⊆ I) (hJ : K ⊆ J)
    (hv : ∀ᵐ x ∂volume.restrict I, p c x {v}ᶜ = 0)
    (hw : ∀ᵐ x ∂volume.restrict J, p c x {w}ᶜ = 0) : v = w := by
  by_contra hne
  apply hp
  filter_upwards [ae_restrict_of_ae_restrict_of_subset hI hv,
    ae_restrict_of_ae_restrict_of_subset hJ hw] with x hx hy
  have hv' : ∀ᵐ r ∂p c x, r = v := hx
  have hw' : ∀ᵐ r ∂p c x, r = w := hy
  have hn : ∀ᵐ r ∂p c x, r ∉ (univ : Set ℝ) :=
    (hv'.and hw').mono (fun _ ⟨hr, hs⟩ _ ↦ hne (hr.symm.trans hs))
  exact measure_eq_zero_iff_ae_notMem.mpr hn

/-- A connected open region covered by rational common bands has one rank if all
nonempty positive bands carry mass. -/
private theorem constant_of_covered {p : RankSection} {c : Bool} {Q : Law} {H : Measure Phase}
    {s : Phase} {T : Set ℝ} (hT : IsOpen T) (hconn : IsConnected T)
    (hcover : T ⊆ commonOpen Q H c s)
    (hdense : ∀ a b : ℝ, 0 < a → a < b → Present p c (Ioo a b))
    (hband : ∀ a b : ℚ, 0 < a → s ∈ common Q H c (Ioo (a:ℝ) b) →
      p.IsConstantRankOn c (Ioo (a:ℝ) b)) : p.IsConstantRankOn c T := by
  classical
  let ι := {q : ℚ × ℚ // 0 < q.1 ∧ s ∈ common Q H c (Ioo (q.1:ℝ) q.2)}
  let B (i : ι) := Ioo (i.val.1:ℝ) i.val.2
  let U (i : ι) := T ∩ B i
  choose R hR using fun i : ι ↦ hband i.val.1 i.val.2 i.property.1 i.property.2
  have hUnion : (⋃ i, U i) = T := by
    apply Subset.antisymm (iUnion_subset fun _ ↦ inter_subset_left)
    intro x hx
    obtain ⟨a, b, ha, hmem, hs⟩ := hcover hx
    exact mem_iUnion_of_mem (⟨(a,b), ha, hs⟩ : ι) ⟨hx,hmem⟩
  obtain ⟨x, hx⟩ := hconn.nonempty
  obtain ⟨i₀, hx₀⟩ := mem_iUnion.mp (hUnion.symm ▸ hx : x ∈ ⋃ i, U i)
  have hjoin {i j : ι} : (U i ∩ U j).Nonempty → R i = R j := by
    rintro ⟨z, ⟨_, hi⟩, _, hj⟩
    let a := max (i.val.1:ℝ) (j.val.1:ℝ)
    let b := min (i.val.2:ℝ) (j.val.2:ℝ)
    have haz : a < z := max_lt hi.1 hj.1
    have hzb : z < b := lt_min hi.2 hj.2
    have hia : (0:ℝ) < i.val.1 := by exact_mod_cast i.property.1
    exact ranked_overlap (hdense a b (hia.trans_le (le_max_left _ _)) (haz.trans hzb))
      (Ioo_subset_Ioo (le_max_left _ _) (min_le_left _ _))
      (Ioo_subset_Ioo (le_max_right _ _) (min_le_right _ _)) (hR i) (hR j)
  refine ⟨R i₀, ?_⟩
  rw [← hUnion, ae_restrict_iUnion_iff]
  intro i
  by_cases hi : (U i).Nonempty
  · have hchain := (hUnion.symm ▸ hconn.isPreconnected).transGen_of_iUnion
      (fun i ↦ hT.inter (isOpen_Ioo (a := (i.val.1:ℝ)) (b := (i.val.2:ℝ)))) i₀ i ⟨x,hx₀⟩ hi
    have heq : R i₀ = R i := by
      clear hi
      induction hchain with
      | single h => exact hjoin h
      | tail _ h ih => exact ih.trans (hjoin h)
    rw [heq]
    exact ae_restrict_of_ae_restrict_of_subset inter_subset_right (hR i)
  · simp [not_nonempty_iff_eq_empty.mp hi]

/-- On a section with dense colour support, the band characterization identifies
all finite positive components and the whole positive axis. -/
theorem components_of_present {p : RankSection} {Q : Law} {H : Measure Phase}
    {s : Phase} (c : Bool)
    (hdense : ∀ a b : ℝ, 0 < a → a < b → Present p c (Ioo a b))
    (hband : ∀ a b : ℚ, 0 < a →
      (s ∈ common Q H c (Ioo (a:ℝ) b) ↔ Present p c (Ioo (a:ℝ) b) ∧
        p.IsConstantRankOn c (Ioo (a:ℝ) b)))
    (haxis : s ∈ common Q H c (Ioi 0) ↔ Present p c (Ioi 0) ∧ p.IsConstantRankOn c (Ioi 0)) :
    (commonOpen Q H c s = Ioi 0 → s ∈ common Q H c (Ioi 0)) ∧
      MaximalOnComponents p c (commonOpen Q H c s) := by
  have hglue {T : Set ℝ} (hT : IsOpen T) (hc : IsConnected T) (hsub : T ⊆ commonOpen Q H c s) :=
    constant_of_covered hT hc hsub hdense (fun a b ha h ↦ ((hband a b ha).mp h).2)
  constructor
  · intro h
    apply haxis.mpr
    have hmass : Present p c (Ioi 0) := fun hzero ↦
      hdense 1 2 one_pos one_lt_two (ae_restrict_of_ae_restrict_of_subset
        (fun _ h ↦ zero_lt_one.trans h.1) hzero)
    exact ⟨hmass, hglue isOpen_Ioi isConnected_Ioi h.ge⟩
  · intro x hx a b ha hab hcomp
    have hsub := connectedComponentIn_subset (commonOpen Q H c s) x
    rw [hcomp] at hsub
    refine ⟨hglue isOpen_Ioo (isConnected_Ioo hab) hsub, ?_⟩
    intro l r hl hla hbr hconstant
    have hwide : Ioo l r ⊆ commonOpen Q H c s := by
      intro z hz
      obtain ⟨u, hlu, huz⟩ := exists_rat_btwn hz.1
      obtain ⟨v, hzv, hvr⟩ := exists_rat_btwn hz.2
      have hu : 0 < u := by exact_mod_cast hl.trans hlu
      refine ⟨u, v, hu, ⟨huz,hzv⟩, (hband u v hu).mpr ⟨hdense _ _ (hl.trans hlu) (huz.trans hzv), ?_⟩⟩
      obtain ⟨R, hR⟩ := hconstant
      exact ⟨R, ae_restrict_of_ae_restrict_of_subset (Ioo_subset_Ioo hlu.le hvr.le) hR⟩
    have hxin : x ∈ Ioo a b := hcomp ▸ mem_connectedComponentIn hx
    have hcc := isPreconnected_Ioo.subset_connectedComponentIn (Ioo_subset_Ioo hla hbr hxin) hwide
    rw [hcomp] at hcc
    obtain ⟨hal, hrb⟩ := (Ioo_subset_Ioo_iff (hla.trans_lt (hab.trans_le hbr))).mp hcc
    exact ⟨hla.antisymm hal, hrb.antisymm hbr⟩

end
end Submission.Obl.E197__common_rank_intervals_of_ordinary_section
