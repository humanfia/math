-- Adapted from this LOT tree, o093/x0334-offer-o063 at 94d8b5d, Submission/Obl/Piccirillo__matchCollaredSolidTori/OpenExtension.lean.
-- Adapted from this LOT tree, o068/x0168 at f671848, Submission/Obl/Piccirillo__straightenHomeomorphNearKnot/OpenExtension.lean.
import Submission.Lib.SquareTubeGeometry
import Submission.Lib.GermLocalization

/-! Extension of a marked tube chart to a homeomorphism of the open solid torus. -/

noncomputable section
namespace Submission.Obl.Piccirillo__matchProductTubesLocally.OpenExtension

open Set Function Topology Filter Metric
open Submission.Lib.SquareTubeGeometry

/-- Successive open embeddings can be assembled when one can enlarge their
images while keeping an arbitrary compact subset of the domain fixed. -/
private theorem extend_by_exhaustion {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (K : CompactExhaustion X) (L : CompactExhaustion Y) (P : (X → Y) → Prop)
    (emb : ∀ f, P f → IsOpenEmbedding f)
    (enlarge : ∀ f, P f → ∀ (A : Set X) (B : Set Y), IsCompact A → IsCompact B →
      ∃ g, P g ∧ EqOn g f A ∧ B ⊆ range g)
    (f : X → Y) (hf : P f) {A : Set X} (hA : IsCompact A) :
    ∃ H : X ≃ₜ Y, EqOn H f A := by
  classical
  obtain ⟨i₀,h₀⟩ := K.exists_superset_of_isCompact hA
  let State := {g : X → Y // P g} × ℕ
  have step (n : ℕ) (s : State) : ∃ t : State,
      s.2 ≤ t.2 ∧ n + 1 ≤ t.2 ∧ EqOn t.1.val s.1.val (K s.2) ∧ L n ⊆ t.1.val '' K t.2 := by
    obtain ⟨g,hg,fix,inc⟩ := enlarge _ s.1.property (K s.2) (L n) (K.isCompact _) (L.isCompact _)
    have hc : IsCompact (g ⁻¹' L n) := (emb g hg).isEmbedding.isCompact_iff.mpr (by
      rw [image_preimage_eq_of_subset inc]
      exact L.isCompact n)
    obtain ⟨m,hm⟩ := K.exists_superset_of_isCompact hc
    let k := max (max m s.2) (n+1)
    refine ⟨(⟨g,hg⟩,k), (le_max_right ..).trans (le_max_left ..), le_max_right ..,fix,?_⟩
    conv_lhs => rw [← image_preimage_eq_of_subset inc]
    exact image_mono (hm.trans (K.subset ((le_max_left ..).trans (le_max_left ..))))
  let seq : ℕ → State := fun n => Nat.rec (⟨f,hf⟩,i₀) (fun k s => (step k s).choose) n
  have spec (n : ℕ) := (step n (seq n)).choose_spec
  have inc (n : ℕ) : (seq n).2 ≤ (seq (n+1)).2 := (spec n).1
  have mono : Monotone fun n => (seq n).2 := monotone_nat_of_le_succ inc
  have above (n : ℕ) : n ≤ (seq n).2 := by cases n with
    | zero => exact Nat.zero_le _
    | succ n => exact (spec n).2.1
  have stable {i j : ℕ} (h : i ≤ j) : EqOn (seq j).1.val (seq i).1.val (K (seq i).2) := by
    induction j, h using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ j hij ih => exact (((spec j).2.2.1).mono (K.subset (mono hij))).trans ih
  let F (x : X) := (seq (K.find x)).1.val x
  have agreement (i : ℕ) : EqOn F (seq i).1.val (K (seq i).2) := by
    intro x hx
    rcases le_total (K.find x) i with hi | hi
    · exact (stable hi (K.subset (above _) (K.mem_find x))).symm
    · exact stable hi hx
  have localForm (x : X) : ∃ n, F =ᶠ[𝓝 x] (seq n).1.val := by
    obtain ⟨n,hn⟩ := K.exists_mem_nhds x
    refine ⟨n, ?_⟩
    filter_upwards [hn] with y hy using agreement n (K.subset (above n) hy)
  have cont : Continuous F := continuous_iff_continuousAt.mpr fun x => by
    obtain ⟨n,hn⟩ := localForm x
    exact ((emb _ (seq n).1.property).continuous.continuousAt).congr_of_eventuallyEq hn
  have opn : IsOpenMap F := isOpenMap_iff_nhds_le.mpr fun x => by
    obtain ⟨n,hn⟩ := localForm x
    rw [hn.eq_of_nhds, Filter.map_congr hn]
    exact isOpenMap_iff_nhds_le.mp (emb _ (seq n).1.property).isOpenMap x
  have inject : Injective F := by
    intro x y eq
    let n := max (K.find x) (K.find y)
    have hx := K.subset ((le_max_left (K.find x) (K.find y)).trans (above n)) (K.mem_find x)
    have hy := K.subset ((le_max_right (K.find x) (K.find y)).trans (above n)) (K.mem_find y)
    exact (emb _ (seq n).1.property).injective ((agreement n hx).symm.trans (eq.trans (agreement n hy)))
  have surj : Surjective F := by
    intro y
    obtain ⟨n,hn⟩ := L.exists_mem y
    obtain ⟨x,hx,eq⟩ := (spec n).2.2.2 hn
    exact ⟨x,(agreement (n+1) hx).trans eq⟩
  exact ⟨(Equiv.ofBijective F ⟨inject,surj⟩).toHomeomorphOfContinuousOpen cont opn, (agreement 0).mono h₀⟩

def normalDisk {B : Type*} (r : ℝ) : Set (B × Plane) := univ ×ˢ closedBall 0 r

theorem normalDisk_compact {B : Type*} [TopologicalSpace B] [CompactSpace B] (r : ℝ) :
    IsCompact (normalDisk (B:=B) r) := isCompact_univ.prod (isCompact_closedBall _ _)

/-- A neighborhood of the whole compact zero section contains a closed tube. -/
theorem closed_tube_in_axis_neighborhood {B : Type*} [PseudoMetricSpace B] [CompactSpace B]
    {U : Set (B × Plane)} (ho : IsOpen U) (hu : normalDisk 0 ⊆ U) :
    ∃ r : ℝ, 0 < r ∧ normalDisk r ⊆ U := by
  obtain ⟨r,hr,h⟩ := (normalDisk_compact 0).exists_cthickening_subset_open ho hu
  refine ⟨r,hr,?_⟩
  rintro ⟨s,v⟩ hv
  have hz : (s, (0 : Plane)) ∈ normalDisk 0 := ⟨trivial, mem_closedBall_self le_rfl⟩
  apply h
  apply closedBall_subset_cthickening hz r
  simpa only [mem_closedBall, Prod.dist_eq, dist_self, dist_zero_right, max_eq_right (norm_nonneg _)]
    using mem_closedBall_zero_iff.mp hv.2

private theorem squeeze_axis {a r : ℝ} (ha : 0 ≤ a) (hr : a < r) (C : Set (Square × Plane))
    (hc : IsCompact C) :
    ∃ (u : (Square × Plane) ≃ₜ (Square × Plane)) (S : Set (Square × Plane)), IsCompact S ∧
      EqOn u id Sᶜ ∧ EqOn u id (productDisk a) ∧ MapsTo u C (productDisk r) := by
  obtain ⟨v,T,hT,outside,fixed,moved⟩ :=
    Submission.Lib.GermLocalization.squeeze_into_ball (0 : Plane) ha hr (hc.image continuous_snd)
  refine ⟨(Homeomorph.refl Square).prodCongr v, univ ×ˢ T,isCompact_univ.prod hT,?_,?_,?_⟩
  · intro x hx
    exact Prod.ext rfl (outside (fun h => hx ⟨trivial,h⟩))
  · intro x hx
    exact Prod.ext rfl (fixed hx.2)
  · intro x hx
    exact ⟨trivial, ball_subset_closedBall (moved (mem_image_of_mem Prod.snd hx))⟩

/-- An open self-embedding carrying the zero section to itself agrees on
every compact set with an ambient homeomorphism of the open solid torus. -/
theorem extend_open_tube_embedding (f : Square × Plane → Square × Plane)
    (hf : IsOpenEmbedding f) (haxis : f '' productDisk 0 = productDisk 0)
    (A : Set (Square × Plane)) (hA : IsCompact A) :
    ∃ H : (Square × Plane) ≃ₜ (Square × Plane), EqOn H f A := by
  let : Nonempty Square := ⟨⟨(1,0), by simp [Prod.norm_def]⟩⟩
  let P (g : Square × Plane → Square × Plane) := IsOpenEmbedding g ∧ g '' productDisk 0 = productDisk 0
  apply extend_by_exhaustion (CompactExhaustion.choice _) (CompactExhaustion.choice _) P
    (fun _ h => h.1) _ f ⟨hf,haxis⟩ hA
  intro g hg K B hK hB
  obtain ⟨oe,axis⟩ := hg
  have ir : productDisk 0 ⊆ range g := axis ▸ image_subset_range ..
  obtain ⟨t,ht,room⟩ := closed_tube_in_axis_neighborhood oe.isOpen_range ir
  let U := {y : Square × Plane | ‖y.2‖ < t / 2}
  have uOpen : IsOpen U := isOpen_lt continuous_snd.norm continuous_const
  have uAxis : productDisk 0 ⊆ U := fun q hq =>
    lt_of_le_of_lt (mem_closedBall_zero_iff.mp hq.2) (half_pos ht)
  obtain ⟨c,hc,pre⟩ := closed_tube_in_axis_neighborhood (uOpen.preimage oe.continuous) (image_subset_iff.mp (show g '' productDisk 0 ⊆ U by rw [axis]; exact uAxis))
  obtain ⟨u,S,hS,ufix,uaxis,uK⟩ := squeeze_axis le_rfl hc K hK
  let e := oe.toOpenPartialHomeomorph g
  obtain ⟨v,rel,_⟩ := Submission.Lib.ChartMotion.transport_compact_support e u S hS
    (show S ⊆ univ from subset_univ _) ufix
  have vg (x) : v (g x) = g (u x) := rel x (show x ∈ univ from trivial)
  have vaxis : EqOn v id (productDisk 0) := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := (show y ∈ g '' productDisk 0 from axis.symm ▸ hy)
    exact (vg x).trans (congrArg g (uaxis hx))
  obtain ⟨b,T,_,_,bfix,move⟩ := squeeze_axis (by positivity : 0 ≤ t/2) (by linarith : t/2 < t)
    (v '' B) (hB.image v.continuous)
  let h := (v.trans b.symm).trans v.symm
  have fixed {y : Square × Plane} (hy : v y ∈ productDisk (t/2)) : h y = y := by
    change v.symm (b.symm (v y)) = y
    have hb : b.symm (v y) = v y := b.symm_apply_eq.mpr (bfix hy).symm
    rw [hb, v.symm_apply_apply]
  have hz : EqOn h id (productDisk 0) := by
    intro x hx
    apply fixed
    rw [vaxis hx, id_eq]
    exact ⟨trivial, closedBall_subset_closedBall (by positivity : 0 ≤ t/2) hx.2⟩
  refine ⟨h ∘ g, ⟨h.isOpenEmbedding.comp oe, ?_⟩, ?_, ?_⟩
  · rw [image_comp,axis,hz.image_eq,image_id]
  · intro x hx
    apply fixed
    rw [vg]
    exact ⟨trivial,mem_closedBall_zero_iff.mpr (show ‖(g (u x)).2‖ < t/2 from pre (uK hx)).le⟩
  · intro y hy
    obtain ⟨x,hx⟩ := room (move (mem_image_of_mem _ hy))
    refine ⟨u.symm x, ?_⟩
    change v.symm (b.symm (v (g (u.symm x)))) = y
    rw [vg,u.apply_symm_apply,hx,b.symm_apply_apply,v.symm_apply_apply]

open LeanEval.KnotTheory Submission.Lib.PolyhedralTorus

private theorem unit_radial_bound {x s : ℝ} (hx : 0 ≤ x) (hs : 0 ≤ s) (h₁ : s < 1) :
    x / Real.sqrt (1+x^2) ≤ s ↔ x ≤ s / Real.sqrt (1-s^2) := by
  have px : 0 < 1+x^2 := by positivity
  have ps : 0 < 1-s^2 := by nlinarith [mul_pos (sub_pos.mpr h₁) (by linarith : 0 < 1+s)]
  rw [div_le_iff₀ (Real.sqrt_pos.mpr px),le_div_iff₀ (Real.sqrt_pos.mpr ps),
    ← sq_le_sq₀ hx (mul_nonneg hs (Real.sqrt_nonneg _)),
    ← sq_le_sq₀ (mul_nonneg hx (Real.sqrt_nonneg _)) hs,
    mul_pow,mul_pow,Real.sq_sqrt px.le,Real.sq_sqrt ps.le]
  constructor <;> intro h <;> nlinarith

/-- Product coordinates on the interior of the closed model tube, with all
normal vectors in the domain and the compact zero section mapping onto the core. -/
theorem interior_tube_chart :
    ∃ e : OpenPartialHomeomorph (Square × Plane) R3,
      e.source = univ ∧ e.target = interior tube ∧ e '' productDisk 0 = core ∧
      ∀ s : ℝ, 0 ≤ s → s < 1 → ∃ R : ℝ, e '' productDisk R = sublevel s := by
  let b : OpenPartialHomeomorph Plane Plane := OpenPartialHomeomorph.univUnitBall
  let d := (OpenPartialHomeomorph.refl Square).prod b
  let e := d.trans squareChart
  have source (q : Square × Plane) : q ∈ e.source := by
    have hb : b q.2 ∈ ball 0 1 := b.map_source (show q.2 ∈ univ from trivial)
    exact ⟨⟨trivial,trivial⟩,productDisk_source (by norm_num : (1:ℝ) < 2) ⟨trivial,ball_subset_closedBall hb⟩⟩
  have target : e.target = interior tube := by
    rw [← sublevel_one,interior_sublevel zero_lt_one (by norm_num)]
    ext x
    constructor
    · intro hx
      obtain ⟨q,hq,rfl⟩ := e.image_source_eq_target ▸ hx
      change depth (squareChart (d q)) < 1
      rw [squareChart_depth (p := d q) hq.2]
      exact mem_ball_zero_iff.mp (b.map_source (show q.2 ∈ univ from trivial))
    · intro (hx : depth x < 1)
      have targetX := sublevel_target (by norm_num : (1:ℝ) < 2) hx.le
      have h := squareChart_depth (squareChart.map_target targetX)
      rw [squareChart.right_inv targetX] at h
      exact ⟨targetX,trivial,mem_ball_zero_iff.mpr (h ▸ hx)⟩
  have same : EqOn e squareChart (productDisk 0) := by
    rintro ⟨s,v⟩ hv
    have hv0 : v = 0 := norm_le_zero_iff.mp (mem_closedBall_zero_iff.mp hv.2)
    subst v
    exact congrArg squareChart (Prod.ext rfl OpenPartialHomeomorph.univUnitBall_apply_zero)
  refine ⟨e,eq_univ_of_forall source,target,same.image_eq.trans
    ((squareChart_image_disk (by norm_num)).trans sublevel_zero),fun s hs h₁ => ?_⟩
  let R := s / Real.sqrt (1-s^2)
  have bounds (q : Square × Plane) : e q ∈ sublevel s ↔ q ∈ productDisk R := by
    change depth (squareChart (d q)) ≤ s ↔ _ ∧ _
    rw [squareChart_depth (p := d q) (source q).2,and_iff_right (mem_univ _),mem_closedBall_zero_iff]
    change ‖(Real.sqrt (1+‖q.2‖^2))⁻¹ • q.2‖ ≤ s ↔ _
    rw [norm_smul,Real.norm_eq_abs,abs_inv,abs_of_nonneg (Real.sqrt_nonneg _),inv_mul_eq_div]
    exact unit_radial_bound (norm_nonneg _) hs h₁
  refine ⟨R,Set.Subset.antisymm (image_subset_iff.mpr fun q hq => (bounds q).mpr hq) ?_⟩
  intro y hy
  have yt : y ∈ e.target := by
    rw [target,← sublevel_one,interior_sublevel zero_lt_one (by norm_num)]
    exact (show depth y ≤ s from hy).trans_lt h₁
  exact ⟨e.symm y,(bounds _).mp ((e.right_inv yt).symm ▸ hy),e.right_inv yt⟩

/-- Extend an embedding of the whole interior, maintaining its values on
a prescribed compact set. Source and target of the result are the full interior. -/
theorem extend_interior_tube_embedding (j : OpenPartialHomeomorph R3 R3)
    (hj : interior tube ⊆ j.source) (hi : j '' interior tube ⊆ interior tube)
    (hm : j '' core = core) (K : Set R3) (hK : IsCompact K) (hKi : K ⊆ interior tube) :
    ∃ H : OpenPartialHomeomorph R3 R3, H.source = interior tube ∧ H.target = interior tube ∧
      EqOn H j K := by
  obtain ⟨e,es,et,ez,_⟩ := interior_tube_chart
  let f := (e.trans j).trans e.symm
  have esx (q : Square × Plane) : q ∈ e.source := es ▸ mem_univ q
  have inside (q : Square × Plane) : e q ∈ interior tube := et ▸ e.map_source (esx q)
  have fs : f.source = univ := eq_univ_of_forall fun q =>
    ⟨⟨esx q,hj (inside q)⟩,show j (e q) ∈ e.target from et.symm ▸ hi (mem_image_of_mem j (inside q))⟩
  have esym : e.symm '' core = productDisk 0 := by
    rw [← ez]
    exact (e.leftInvOn.mono (fun _ _ => esx _)).image_image
  have fz : f '' productDisk 0 = productDisk 0 := by
    change (e.symm ∘ j ∘ e) '' productDisk 0 = _
    rw [image_comp,image_comp,ez,hm,esym]
  have Ki : K ⊆ e.target := et.symm ▸ hKi
  obtain ⟨v,agree⟩ := extend_open_tube_embedding f (f.isOpenEmbedding fs) fz (e.symm '' K)
    (hK.image_of_continuousOn (e.symm.continuousOn.mono Ki))
  let H := e.symm.trans (v.toOpenPartialHomeomorph.trans e)
  have dom : H.source = e.target := by
    ext x
    exact ⟨fun hx => hx.1, fun hx => ⟨hx,trivial,esx _⟩⟩
  have ran : H.target = e.target := by
    ext x
    exact ⟨fun hx => hx.1.1,fun hx => ⟨⟨hx,trivial⟩,esx _⟩⟩
  refine ⟨H,dom.trans et,ran.trans et,?_⟩
  intro x hx
  change e (v (e.symm x)) = j x
  rw [agree (mem_image_of_mem _ hx)]
  change e (e.symm (j (e (e.symm x)))) = j x
  rw [e.right_inv (Ki hx),e.right_inv (show j x ∈ e.target from et.symm ▸ hi (mem_image_of_mem _ (hKi hx)))]

private theorem normal_dilation {R : ℝ} (hR : 0 < R) :
    ∃ d : OpenPartialHomeomorph R3 R3, ∀ r : ℝ, r < 2 → R*r < 2 →
      sublevel r ⊆ d.source ∧ d '' sublevel r = sublevel (R*r) := by
  let a := (Homeomorph.refl Square).prodCongr (Homeomorph.smulOfNeZero (α := Plane) R hR.ne')
  let d := squareChart.symm.trans (a.toOpenPartialHomeomorph.trans squareChart)
  refine ⟨d,?_⟩
  intro r hr hRr
  have disk (q : Square × Plane) : q ∈ productDisk r ↔ a q ∈ productDisk (R*r) := by
    change (_ ∧ q.2 ∈ closedBall 0 r) ↔ (_ ∧ R • q.2 ∈ closedBall 0 (R*r))
    simp [norm_smul,abs_of_pos hR,hR]
  have dom (q : Square × Plane) (hq : q ∈ productDisk r) : squareChart q ∈ d.source := by
    have hs := productDisk_source hr hq
    refine ⟨squareChart.map_source hs,trivial,?_⟩
    change a (squareChart.symm (squareChart q)) ∈ squareChart.source
    rw [squareChart.left_inv hs]
    exact productDisk_source hRr ((disk q).mp hq)
  have calc_d (q : Square × Plane) (hq : q ∈ productDisk r) : d (squareChart q) = squareChart (a q) := by
    change squareChart (a (squareChart.symm (squareChart q))) = _
    rw [squareChart.left_inv (productDisk_source hr hq)]
  rw [← squareChart_image_disk hr,← squareChart_image_disk hRr]
  refine ⟨image_subset_iff.mpr (fun _ => dom _),?_⟩
  ext y
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    exact ⟨a q,(disk q).mp hq,(calc_d q hq).symm⟩
  · rintro ⟨q,hq,rfl⟩
    have hback := (disk (a.symm q)).mpr (by rwa [a.apply_symm_apply])
    exact ⟨_,⟨a.symm q,hback,rfl⟩,(calc_d _ hback).trans (congrArg squareChart (a.apply_symm_apply q))⟩

/-- A same-core chart tube is the image of a concentric model tube under a
homeomorphism defined on the entire open solid torus. -/
theorem match_interior_tube (p : Chart tube) (hm : p.mark = core) :
    ∃ (s : ℝ) (H : OpenPartialHomeomorph R3 R3), 0 < s ∧ s < 1 ∧
      H.source = interior tube ∧ H.target = interior tube ∧
      H '' sublevel s = p.carrier ∧ H '' core = core := by
  obtain ⟨R,h₁R,hR,hroom,hinside⟩ := chart_room p
  have hpos := zero_lt_one.trans h₁R
  obtain ⟨d,levels⟩ := normal_dilation hpos
  obtain ⟨hd,him⟩ := levels 1 (by norm_num) (by simpa)
  rw [mul_one,sublevel_one] at him
  rw [sublevel_one] at hd
  let s := R⁻¹
  have hs : 0 < s := inv_pos.mpr hpos
  have hs₁ : s < 1 := inv_lt_one_of_one_lt₀ h₁R
  have hRs : R*s = 1 := mul_inv_cancel₀ hpos.ne'
  obtain ⟨_,inner⟩ := levels s (hs₁.trans (by norm_num)) (by rw [hRs]; norm_num)
  rw [hRs,sublevel_one] at inner
  obtain ⟨_,zero⟩ := levels 0 (by norm_num) (by simp)
  rw [mul_zero,sublevel_zero] at zero
  let j := d.trans p.coord
  have jt : tube ⊆ j.source := fun x hx => ⟨hd hx,hroom (him ▸ mem_image_of_mem d hx)⟩
  have ji : j '' interior tube ⊆ interior tube := by
    change (p.coord ∘ d) '' interior tube ⊆ _
    rw [image_comp]
    exact (image_mono ((image_mono interior_subset).trans him.subset)).trans hinside
  have jm : j '' core = core := by
    change (p.coord ∘ d) '' core = _
    rw [image_comp,zero]
    exact hm
  have Ksub : sublevel s ⊆ interior tube := by
    rw [← sublevel_one,interior_sublevel zero_lt_one (by norm_num)]
    exact fun _ h => lt_of_le_of_lt h hs₁
  obtain ⟨H,dom,ran,agree⟩ := extend_interior_tube_embedding j (interior_subset.trans jt)
    ji jm (sublevel s) (sublevel_compact (hs₁.trans (by norm_num))) Ksub
  refine ⟨s,H,hs,hs₁,dom,ran,agree.image_eq.trans ?_,?_⟩
  · change (p.coord ∘ d) '' sublevel s = p.carrier
    rw [image_comp,inner]
    rfl
  · exact (agree.mono (sublevel_zero ▸ sublevel_mono hs.le)).image_eq.trans jm

end Submission.Obl.Piccirillo__matchProductTubesLocally.OpenExtension
