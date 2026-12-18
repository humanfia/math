import Submission.Obl.Clifford__interiorJetBounds.Transfer
import Submission.Lib.CliffordRound
import Submission.Lib.CliffordStationary.Defect

/-! Localizing the given inverse near the closed inner part of the tube. -/
noncomputable section
open Set Filter
open CliffordGaussianReturn hiding disk
open Submission.Lib.CliffordGauge Submission.Lib.CliffordProfile Submission.Lib.CliffordRound
open Submission.Obl.Clifford__interiorJetBounds (unitScale unitRep unit_cont innerTube)
open Submission.Obl.Clifford__interiorJetBounds.Frame (level compact_base smooth_tube
    section_ne den_pos dilate dilate_one)
open scoped Topology ContDiff
namespace Submission.Obl.Clifford__roundDescent

variable {H : Profile} {δ : ℝ} {J : Y → X} {p q : Point} {r a : ℝ}

abbrev Coords := Y × ℝ × ℝ

def Inverts (H : Profile) (δ : ℝ) (J : Y → X) (G : Point → Coords) : Prop :=
  ∀ y ∈ disk, ∀ r : ℝ, |r| < δ → ∀ a : ℝ, 0 < a →
    G (frame H J (y,r,a)) = (y,r,a)

theorem positive_tube (T : TubeChart H δ J) {G : Point → Coords} (hG : Inverts H δ J G)
    (hq : q ∈ unitSection) (hz : H q = 0) (hr : |r| < δ) : 0 < level (tube H q r) := by
  refine Submission.Lib.CliffordStationary.mass_pos (p := tube H q r) hq.1 ?_
  obtain ⟨y,hy,rfl⟩ := T.bij.surjOn (show q ∈ {q ∈ unitSection | H q = 0} from ⟨hq,hz⟩)
  intro he
  have hv (a : ℝ) (ha : 0 < a) : (G 0).2.2 = a := by
    have h := hG y hy r hr a ha
    have h₀ : frame H J (y,r,a) = 0 := by simp [frame,he]
    rw [h₀] at h
    exact congrArg (fun z : Coords => z.2.2) h
  linarith [hv 1 one_pos, hv 2 (by norm_num)]

theorem inner_compact (hH : Admissible H) (T : TubeChart H δ J)
    {G : Point → Coords} (hG : Inverts H δ J G) : IsCompact (innerTube H δ) := by
  apply ((compact_base hH).prod isCompact_Icc).image_of_continuousOn
  rintro ⟨q,r⟩ ⟨hq,hr⟩
  have ht : |r| < δ := (abs_le.mpr hr).trans_lt (by linarith [T.width])
  have hl := positive_tube T hG hq.1 hq.2 ht
  exact ((unit_cont hl).comp (f := fun t : Point × ℝ => tube H t.1 t.2)
    (x := (q,r)) (smooth_tube (r := r) hH (section_ne hq.1)
    (den_pos hq.1)).continuousAt).continuousWithinAt

def safe (H : Profile) (δ : ℝ) (J : Y → X) (G : Point → Coords) : Set Point :=
  {p | -1 < p.2 ∧ frame H J (G p) = p ∧ ContDiffAt ℝ ∞ G p ∧
      |(G p).2.1| < δ ∧ 0 < (G p).2.2}

structure Patch (H : Profile) (δ : ℝ) (J : Y → X) where
  G : Point → Coords
  inv : Inverts H δ J G
  χ : Profile
  sm : ContDiff ℝ ∞ χ
  ok : tsupport χ ⊆ safe H δ J G
  one : ∀ p ∈ innerTube H δ, χ p = 1

theorem patch_exists (hH : Admissible H) (T : TubeChart H δ J) :
    Nonempty (Patch H δ J) := by
  obtain ⟨G,hG⟩ := T.inverse
  have hi : Inverts H δ J G := fun y hy r hr a ha => (hG y hy r hr a ha).1.self_of_nhds
  have hs : innerTube H δ ⊆ interior (safe H δ J G) := by
    rintro _ ⟨⟨q,r⟩,⟨hq,hr⟩,rfl⟩
    have ht : |r| < δ := (abs_le.mpr hr).trans_lt (by linarith [T.width])
    have hl := positive_tube T hi hq.1 hq.2 ht
    have ha : 0 < unitScale (tube H q r) := inv_pos.mpr (Real.sqrt_pos.mpr hl)
    obtain ⟨y,hy,hq'⟩ := T.bij.surjOn hq
    change base J y = q at hq'
    subst q
    let a := unitScale (tube H (base J y) r)
    let p := frame H J (y,r,a)
    have hp : -1 < p.2 := neg_one_lt_zero.trans_le
      (mul_nonneg (sq_nonneg a) hq.1.1)
    have hg := (hG y hy r ht a ha).2
    have hd : ContinuousAt G p := hg.self_of_nhds.2.continuousAt
    have hb : |(G p).2.1| < δ := by dsimp [p]; rw [hi y hy r ht a ha]; exact ht
    have hc : 0 < (G p).2.2 := by dsimp [p]; rw [hi y hy r ht a ha]; exact ha
    change p ∈ interior _
    rw [mem_interior_iff_mem_nhds]
    filter_upwards [continuousAt_snd.eventually (lt_mem_nhds hp),hg,
      hd.snd.fst.abs.eventually (gt_mem_nhds hb),hd.snd.snd.eventually (lt_mem_nhds hc)]
      with u hu hgu hbu hcu using ⟨hu,hgu.1,hgu.2,hbu,hcu⟩
  have hclosed := (inner_compact hH T hi).isClosed
  obtain ⟨U,hU,hsub,hcl⟩ := normal_exists_closure_subset hclosed isOpen_interior hs
  obtain ⟨χ,hχ,_,he,ho⟩ := exists_contDiff_support_eq_eq_one_iff (n := ⊤) hU hclosed hsub
  refine ⟨⟨G,hi,χ,hχ,?_,fun p hp => (ho p).mp hp⟩⟩
  rw [tsupport,he]
  exact hcl.trans interior_subset

theorem Patch.coordinates (P : Patch H δ J) (hp : p ∈ tsupport P.χ) (hs : 0 ≤ p.2) :
    (P.G p).1 ∈ disk := by
  obtain ⟨_,he,_,_,ha⟩ := P.ok hp
  rw [← he] at hs
  change 0 ≤ (P.G p).2.2 ^ 2 * (1 - dot (P.G p).1 (P.G p).1) at hs
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hs (sq_pos_of_pos ha))

theorem Patch.off (P : Patch H δ J) (hp : p ∉ tsupport P.χ) : P.χ =ᶠ[𝓝 p] 0 := by
  filter_upwards [(isClosed_tsupport P.χ).isOpen_compl.mem_nhds hp] with z hz
  exact of_not_not fun hn => hz (subset_tsupport P.χ hn)

end Submission.Obl.Clifford__roundDescent
