import Submission.Lib.Bidisk
import Submission.Lib.KnotTrace
import Submission.Obl.Piccirillo__linearizeBidiskDifference.Filling

namespace Submission.Obl.Piccirillo__linearizeBidiskDifference

open Set Function Filter Topology ContinuousLinearMap LeanEval.KnotTheory Submission.Lib.KnotTrace
open Submission.Lib.Bidisk
open scoped ContinuousMap

noncomputable section

theorem continuous_extension {X E : Type} [TopologicalSpace X] [NormalSpace X]
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    {f : X → E} {K : Set X} (hK : IsClosed K) (hf : ContinuousOn f K) :
    ∃ g : C(X,E), EqOn g f K := by
  let F : C(K,E) := ⟨K.domRestrict f, continuousOn_iff_continuous_domRestrict.mp hf⟩
  obtain ⟨g,hg⟩ := F.exists_restrict_eq hK
  exact ⟨g, fun x hx => DFunLike.congr_fun hg ⟨x,hx⟩⟩

private theorem convex_disk : Convex ℝ disk2 := by
  have hs : disk2 = Complex.equivRealProdCLM.symm ⁻¹' Metric.closedBall 0 1 := by
    apply Set.ext
    intro p
    change p ∈ disk2 ↔ Complex.equivRealProdCLM.symm p ∈ Metric.closedBall 0 1
    rw [mem_disk, radius_norm, Metric.mem_closedBall, dist_zero_right]
  rw [hs]
  exact (convex_closedBall (0 : ℂ) 1).linear_preimage Complex.equivRealProdCLM.symm.toLinearMap

theorem frame_invertible {B : Plane × Plane →L[ℝ] FourSpace} (hB : Injective B) : B.IsInvertible := by
  have eq : Module.finrank ℝ (Plane × Plane) = Module.finrank ℝ FourSpace := by
    norm_num [Plane,FourSpace,R3,Module.finrank_prod,finrank_euclideanSpace_fin]
  exact ⟨ContinuousLinearEquiv.ofBijective B (LinearMap.ker_eq_bot.mpr hB) (LinearMap.range_eq_top.mpr
    ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank eq).mp hB)),rfl⟩

private theorem extra_injective {A : Plane →L[ℝ] FourSpace} (hi : Injective A) {v : FourSpace}
    (hv : v ∉ range A) :
    Injective (A.coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight v)) := by
  apply (injective_iff_map_eq_zero _).mpr
  rintro ⟨x,r⟩ h
  change A x + r • v = 0 at h
  have hr : r = 0 := by
    by_contra hn
    apply hv
    refine ⟨(-r⁻¹) • x, ?_⟩
    rw [map_smul, eq_neg_of_add_eq_zero_left h, smul_neg, neg_smul, neg_neg, smul_smul,
      inv_mul_cancel₀ hn, one_smul]
  subst r
  exact Prod.ext (hi (by simpa using h)) rfl

private def averaged (d : Plane → FourSpace) (z : Plane × Plane) : Plane →L[ℝ] FourSpace :=
  ∫ s : ℝ in 0..1, fderiv ℝ d (z.1+s • z.2)

private theorem averaged_continuous {d : Plane → FourSpace} (hs : ContDiff ℝ 1 d) :
    Continuous (averaged d) :=
  intervalIntegral.continuous_parametric_intervalIntegral_of_continuous'
    (f := fun (z : Plane × Plane) (s : ℝ) => fderiv ℝ d (z.1+s • z.2))
    (hs.continuous_fderiv (by decide) |>.comp (by fun_prop)) _ _

private theorem averaged_zero (d : Plane → FourSpace) (q : Plane) : averaged d (q,0) = fderiv ℝ d q := by
  simp [averaged]

private theorem averaged_eval {d : Plane → FourSpace} (hs : ContDiff ℝ 1 d) (q v : Plane) :
    averaged d (q,v) v = d (q+v) - d q := by
  have cA : Continuous fun s : ℝ => fderiv ℝ d (q+s • v) :=
    (hs.continuous_fderiv (by decide)).comp (by fun_prop)
  have derivative (s : ℝ) : HasDerivAt (fun r : ℝ => d (q+r • v)) (fderiv ℝ d (q+s • v) v) s := by
    have h := ((hs.differentiable (by decide)) (q+s • v)).hasFDerivAt.comp_hasDerivAt s
      (((hasDerivAt_id s).smul_const v).const_add q)
    simpa [Function.comp_def] using! h
  rw [averaged, ContinuousLinearMap.intervalIntegral_apply (cA.intervalIntegrable ..)]
  simpa using intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1) (fun s _ => derivative s)
    ((cA.clm_apply continuous_const).intervalIntegrable ..)

private theorem boundary_compact : CompactSpace boundary := by
  apply isCompact_iff_compactSpace.mp
  rw [← show (circle1 ×ˢ disk2) ∪ (disk2 ×ˢ circle1) = boundary from Set.ext (fun _ => mem_faces)]
  exact (circle_compact.prod Lib.SliceHandle.disk2_compact).union
    (Lib.SliceHandle.disk2_compact.prod circle_compact)

private abbrev Z := unitInterval × boundary

private def atP (z : Z) := z.2.val.1
private def atQ (z : Z) := z.2.val.2
private def delta (z : Z) := atP z - atQ z
private def avgAt (d : Plane → FourSpace) (z : Z) := averaged d (atQ z, z.1.val • delta z)

private theorem avg_c {d : Plane → FourSpace} (hs : ContDiff ℝ 1 d) : Continuous (avgAt d) :=
  (averaged_continuous hs).comp (by dsimp [atQ, delta, atP]; fun_prop)

private theorem avg_nonzero {d : Plane → FourSpace} (hs : ContDiff ℝ 1 d) (hi : InjOn d disk2)
    (hA : ∀ q ∈ disk2, Injective (fderiv ℝ d q)) (z : Z) (hn : atP z ≠ atQ z) :
    avgAt d z (delta z) ≠ 0 := by
  have hp := z.2.property.1
  have hq := z.2.property.2.1
  intro h
  by_cases ht : z.1.val = 0
  · have he : fderiv ℝ d (atQ z) (delta z) = 0 := by
      simpa only [avgAt,ht,zero_smul,averaged_zero] using h
    exact hn (sub_eq_zero.mp (hA (atQ z) hq (he.trans (map_zero _).symm)))
  · have he := averaged_eval hs (atQ z) (z.1.val • delta z)
    rw [map_smul, show averaged d (atQ z, z.1.val • delta z) (delta z) = 0 from h, smul_zero] at he
    have inside : atQ z + z.1.val • delta z ∈ disk2 := convex_disk.add_smul_sub_mem hq hp z.1.property
    have eq := hi inside hq (sub_eq_zero.mp he.symm)
    have hz : z.1.val • delta z = 0 := add_left_cancel (eq.trans (add_zero _).symm)
    exact hn (sub_eq_zero.mp ((smul_eq_zero.mp hz).resolve_left ht))

private theorem uniform_event {X : Type} [TopologicalSpace X] [CompactSpace X]
    {P : ℝ × X → Prop} (H : ∀ x, ∀ᶠ z in 𝓝 (0,x), P z) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ x, P (h,x) := by
  simpa only [Set.mem_univ, forall_const] using
    (isCompact_univ (X := X)).eventually_forall_of_forall_eventually (P := fun h x => P (h,x)) (fun x _ => H x)

/-- Rescale the difference at the moving point q+t(p-q). Off the diagonal the
secant never vanishes. On the diagonal its two tangent columns and the prescribed
third column remain independent under small perturbations. -/
private theorem small_secants {d : Plane → FourSpace} (hs : ContDiff ℝ 1 d) (hi : InjOn d disk2)
    (hA : ∀ q ∈ disk2, Injective (fderiv ℝ d q)) (W : C(ℝ × Plane, FourSpace))
    (hn : ∀ u ∈ circle1, W (0,u) ∉ range (fderiv ℝ d u)) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z : Z, h ≠ 0 →
      avgAt d z (delta z) - h • W (z.1.val * h, atQ z) ≠ 0 := by
  let _ := boundary_compact
  let w (s : ℝ × Z) := W (s.2.1.val * s.1, atQ s.2)
  have cw : Continuous w := W.continuous.comp (by dsimp [atQ]; fun_prop)
  let M (s : ℝ × Z) := (avgAt d s.2).coprod ((ContinuousLinearMap.id ℝ ℝ).smulRight (w s))
  have cA : Continuous (fun s : ℝ × Z => avgAt d s.2) := (avg_c hs).comp continuous_snd
  have cB : Continuous (fun s : ℝ × Z => (ContinuousLinearMap.id ℝ ℝ).smulRight (w s)) :=
    (smulRightL ℝ ℝ FourSpace (ContinuousLinearMap.id ℝ ℝ)).continuous.comp cw
  have cM : Continuous M :=
    (cA.clm_comp (continuous_const (y := fst ℝ Plane ℝ))).add
      (cB.clm_comp (continuous_const (y := snd ℝ Plane ℝ)))
  apply uniform_event (P := fun s => s.1 ≠ 0 → avgAt d s.2 (delta s.2) - s.1 • w s ≠ 0)
  intro z
  by_cases hpq : atP z = atQ z
  · have hc : atQ z ∈ circle1 := z.2.2.2.2.elim (fun h => hpq ▸ h) id
    have inj : Injective (M (0,z)) := by
      simpa [M,w,avgAt,delta,hpq,averaged_zero] using extra_injective (hA (atQ z) z.2.2.2.1) (hn (atQ z) hc)
    filter_upwards [cM.continuousAt (ContinuousLinearMap.isOpen_injective.mem_nhds inj)] with s hs' ht hz
    have e : M s (delta s.2,-s.1) = M s 0 := by simpa [M,coprod_apply, sub_eq_add_neg] using hz
    exact ht (by simpa using congrArg Prod.snd (hs' e))
  · have c : Continuous (fun s : ℝ × Z => avgAt d s.2 (delta s.2) - s.1 • w s) :=
      (((avg_c hs).comp continuous_snd).clm_apply (by dsimp [delta,atP,atQ]; fun_prop)).sub (continuous_fst.smul cw)
    have h0 : avgAt d z (delta z) - (0 : ℝ) • w (0,z) ≠ 0 := by simpa using avg_nonzero hs hi hA z hpq
    have he : ∀ᶠ s in 𝓝 ((0 : ℝ),z), avgAt d s.2 (delta s.2) - s.1 • w s ≠ 0 :=
      (c.continuousAt (x := (0,z))).eventually_ne h0
    exact he.mono (fun _ h _ => h)


private theorem cP : Continuous atP := continuous_fst.comp (continuous_subtype_val.comp continuous_snd)
private theorem cQ : Continuous atQ := continuous_snd.comp (continuous_subtype_val.comp continuous_snd)
private theorem cT : Continuous (fun z : Z => z.1.val) := by fun_prop
private theorem q_mem (z : Z) : atQ z ∈ disk2 := z.2.property.2.1

/-- Erase the tangential shift uniformly in the width. At zero width, a point
with vanishing normal coordinate is strictly inside the source disk. Its radial
segment is disjoint from the circle on the opposite face. -/
private theorem small_shifts (a b : Plane → Plane) (ca : ContinuousOn a disk2)
    (cb : ContinuousOn b disk2) (nb : ∀ q ∈ circle1, b q ≠ 0) :
    ∀ᶠ h in 𝓝 (0 : ℝ), ∀ z : Z,
      (atP z - z.1.val • (atQ z + h • a (atQ z)), b (atQ z)) ≠ (0 : Plane × Plane) := by
  let _ := boundary_compact
  let K (s : ℝ × Z) := (atP s.2 - s.2.1.val • (atQ s.2 + s.1 • a (atQ s.2)), b (atQ s.2))
  have cK : Continuous K :=
    ((cP.comp continuous_snd).sub ((cT.comp continuous_snd).smul
      ((cQ.comp continuous_snd).add (continuous_fst.smul
        ((ca.comp_continuous cQ q_mem).comp continuous_snd))))).prodMk
      ((cb.comp_continuous cQ q_mem).comp continuous_snd)
  apply uniform_event (P := fun s => K s ≠ 0)
  intro z
  apply (cK.continuousAt (x := (0,z))).eventually_ne
  intro eq
  have bz : b (atQ z) = 0 := congrArg Prod.snd eq
  have hq : atQ z ∉ circle1 := fun h => nb _ h bz
  have hp : atP z ∈ circle1 := z.2.2.2.2.resolve_right hq
  have ep : atP z = z.1.val • atQ z := sub_eq_zero.mp (by simpa [K] using congrArg Prod.fst eq)
  have hr : radius (atQ z) < 1 := lt_of_le_of_ne ((mem_disk _).mp (q_mem z)) (mt (mem_circle _).mpr hq)
  have he := (mem_circle _).mp hp
  rw [ep,radius_smul,abs_of_nonneg z.1.property.1] at he
  nlinarith [mul_le_mul_of_nonneg_right z.1.property.2 (radius_nonneg (atQ z))]

/-- A continuously varying change of linear coordinates on the base disk
acts on every value of a nonzero filling. -/
private theorem filling_coordinates {f : Plane × Plane → FourSpace}
    (C : Plane → Plane × Plane →L[ℝ] FourSpace)
    (cC : ContinuousOn C disk2) (hC : ∀ q ∈ disk2, (C q).IsInvertible)
    (h : HasNonzeroFilling f) :
    HasNonzeroFilling (fun z => (C z.2).inverse (f z)) := by
  obtain ⟨F,cF,nF,bF⟩ := h
  have cI : ContinuousOn (fun q => (C q).inverse) disk2 := fun q hq =>
    ((hC q hq).contDiffAt_map_inverse (n := 1)).continuousAt.comp_continuousWithinAt (cC q hq)
  refine ⟨fun z => (C z.2).inverse (F z),
    (cI.comp (s := disk2 ×ˢ disk2) continuous_snd.continuousOn (fun _ hz => hz.2)).clm_apply cF, ?_, ?_⟩
  · intro z hz he
    exact nF z hz ((hC _ hz.2).inverse.injective (he.trans (map_zero _).symm))
  · intro z hz
    exact congrArg ((C z.2).inverse) (bF hz)

private theorem cancel_tangent {C : Plane × Plane →L[ℝ] FourSpace} (hC : C.IsInvertible)
    {A : Plane →L[ℝ] FourSpace} (hA : ∀ v, C (v,0) = A v) (v : Plane) (w : FourSpace)
    (h : ℝ) (hh : h ≠ 0) :
    let x := C.inverse (A v - h • w)
    (x.1, (-h⁻¹) • x.2) = (v-h • (C.inverse w).1, (C.inverse w).2) := by
  dsimp only
  rw [map_sub, map_smul, ← hA, hC.inverse_apply_self]
  apply Prod.ext
  · rfl
  · change (-h⁻¹) • ((0 : Plane) - h • (C.inverse w).2) = _
    rw [zero_sub, smul_neg, neg_smul, neg_neg, smul_smul, inv_mul_cancel₀ hh, one_smul]


private theorem linearize_continuous (d : Plane → FourSpace) (N : Plane → Plane →L[ℝ] FourSpace)
    (W : C(ℝ × Plane, FourSpace)) (hs : ContDiff ℝ 1 d) (hi : InjOn d disk2)
    (cN : ContinuousOn N disk2)
    (inj : ∀ q ∈ disk2, Injective ((fderiv ℝ d q).coprod (N q)))
    (hn : ∀ u ∈ circle1, W (0,u) ∉ range (fderiv ℝ d u))
    (fill : ∀ h ∈ Ioc (0 : ℝ) (1/2), HasNonzeroFilling (fun z => d z.1 - d z.2 - h • W (h,z.2))) :
    HasNonzeroFilling (fun z => (z.1, (((fderiv ℝ d z.2).coprod (N z.2)).inverse (W (0,z.2))).2)) := by
  let A := fderiv ℝ d
  let C (q : Plane) := (A q).coprod (N q)
  have cA : Continuous A := hs.continuous_fderiv (by decide)
  have cC : ContinuousOn C disk2 := by
    have c := (coprodEquivL (𝕜 := ℝ) (E := Plane) (F := Plane) (G := FourSpace) ℝ).continuous.comp_continuousOn
      (cA.continuousOn.prodMk cN)
    exact c.congr (fun _ _ => rfl)
  have inv (q : Plane) (hq : q ∈ disk2) : (C q).IsInvertible := frame_invertible (inj q hq)
  have hA (q : Plane) (hq : q ∈ disk2) : Injective (A q) := by
    intro x y eq
    have e : C q (x,0) = C q (y,0) := by simpa [C] using eq
    exact congrArg Prod.fst (inj q hq e)
  let a (q : Plane) := ((C q).inverse (W (0,q))).1
  let b (q : Plane) := ((C q).inverse (W (0,q))).2
  have cc : ContinuousOn (fun q => (C q).inverse (W (0,q))) disk2 := by
    have cI : ContinuousOn (fun q => (C q).inverse) disk2 := fun q hq =>
      ((inv q hq).contDiffAt_map_inverse (n := 1)).continuousAt.comp_continuousWithinAt (cC q hq)
    exact cI.clm_apply (W.continuous.comp (continuous_const.prodMk continuous_id)).continuousOn
  have nb (q : Plane) (hq : q ∈ circle1) : b q ≠ 0 := by
    intro hz
    have eq : C q (a q,b q) = W (0,q) := (inv q (circle_disk hq)).self_apply_inverse _
    rw [hz] at eq
    exact hn q hq ⟨a q, by simpa [C,A] using eq⟩
  have good := (small_secants hs hi hA W hn).and (small_shifts a b cc.fst cc.snd nb)
  have pos : ∀ᶠ h in 𝓝[>] (0 : ℝ), 0 < h := self_mem_nhdsWithin
  have small : ∀ᶠ h in 𝓝[>] (0 : ℝ), h < 1/2 :=
    (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2)).filter_mono nhdsWithin_le_nhds
  obtain ⟨h, ⟨h0, hu⟩, sec, shift⟩ := ((pos.and small).and (good.filter_mono nhdsWithin_le_nhds)).exists
  let lin (z : Plane × Plane) := A z.2 (z.1-z.2) - h • W (0,z.2)
  have hl : NullOffZero (fun z : boundary => lin z.val) := by
    let G (z : Z) := avgAt d z (delta z) - h • W (z.1.val*h,atQ z)
    apply (null_of_filling (fill h ⟨h0,hu.le⟩)).deform G
    · exact ((avg_c hs).clm_apply (cP.sub cQ)).sub
        ((continuous_const (y := h)).smul (W.continuous.comp ((cT.mul_const h).prodMk cQ)))
    · exact fun z => sec z h0.ne'
    · intro z
      simp [G,avgAt,delta,atQ,atP,lin,A,averaged_zero]
    · intro z
      simp only [G,avgAt,delta,atQ,atP,(show (1 : unitInterval).val = 1 from rfl),one_mul,one_smul,averaged_eval hs]
      rw [show z.val.2 + (z.val.1 - z.val.2) = z.val.1 by abel]
  have hc := null_of_filling (filling_coordinates C cC inv (filling_of_null (f := lin) hl))
  let g (v : Plane × Plane) := (v.1, (-h⁻¹) • v.2)
  have ng (v : Plane × Plane) (hv : v ≠ 0) : g v ≠ 0 := by
    intro eq
    have hz : (-h⁻¹) • v.2 = 0 := congrArg Prod.snd eq
    have hx : v.1 = 0 := congrArg Prod.fst eq
    exact hv (Prod.ext hx ((smul_eq_zero.mp hz).resolve_left (neg_ne_zero.mpr (inv_ne_zero h0.ne'))))
  apply filling_of_null
  have cg : Continuous g := continuous_fst.prodMk ((continuous_const (y := -h⁻¹)).smul continuous_snd)
  apply (hc.map g cg ng).deform
    (fun z : Z => (atP z - z.1.val • (atQ z + h • a (atQ z)), b (atQ z)))
  · exact (cP.sub (cT.smul (cQ.add ((continuous_const (y := h)).smul (cc.fst.comp_continuous cQ q_mem))))).prodMk
      (cc.snd.comp_continuous cQ q_mem)
  · exact shift
  · intro z
    simp [atP,atQ,b,C,A]
  · intro z
    have he := cancel_tangent (inv _ z.2.2.1) (A := A z.val.2)
      (fun v => by simp [C]) (z.val.1-z.val.2) (W (0,z.val.2)) h h0.ne'
    change (_, _) = g ((C z.val.2).inverse (lin z.val))
    rw [show g ((C z.val.2).inverse (lin z.val)) = _ from he]
    simp [atP,atQ,a,b,sub_sub]

private theorem filling_congr {E : Type} [TopologicalSpace E] [Zero E] {f g : Plane × Plane → E}
    (hf : HasNonzeroFilling f) (eq : EqOn f g ((circle1 ×ˢ disk2) ∪ (disk2 ×ˢ circle1))) :
    HasNonzeroFilling g := by
  obtain ⟨F,cF,nF,bF⟩ := hf
  exact ⟨F,cF,nF,bF.trans eq⟩

theorem linearizeBidiskDifference (d : Plane → FourSpace) (N : Plane → Plane →L[ℝ] FourSpace)
    (W : ℝ × Plane → FourSpace) (hs : ContDiff ℝ 1 d) (hi : InjOn d disk2)
    (cN : ContinuousOn N disk2)
    (inj : ∀ q ∈ disk2, Injective ((fderiv ℝ d q).coprod (N q)))
    (cW : ContinuousOn W (Icc (0 : ℝ) (1/2) ×ˢ disk2))
    (hn : ∀ u ∈ circle1, W (0,u) ∉ range (fderiv ℝ d u))
    (fill : ∀ h ∈ Ioc (0 : ℝ) (1/2), HasNonzeroFilling (fun z => d z.1 - d z.2 - h • W (h,z.2))) :
    HasNonzeroFilling (fun z => (z.1, (((fderiv ℝ d z.2).coprod (N z.2)).inverse (W (0,z.2))).2)) := by
  obtain ⟨V,eV⟩ := continuous_extension (isClosed_Icc.prod Lib.SliceHandle.disk2_compact.isClosed) cW
  have e0 (q : Plane) (hq : q ∈ disk2) : V (0,q) = W (0,q) := eV ⟨⟨le_rfl,by norm_num⟩,hq⟩
  have nf (u : Plane) (hu : u ∈ circle1) : V (0,u) ∉ range (fderiv ℝ d u) := e0 u (circle_disk hu) ▸ hn u hu
  have fillings (h : ℝ) (hh : h ∈ Ioc (0 : ℝ) (1/2)) :
      HasNonzeroFilling (fun z => d z.1 - d z.2 - h • V (h,z.2)) := by
    apply filling_congr (fill h hh)
    intro z hz
    have eq : V (h,z.2) = W (h,z.2) := eV ⟨⟨hh.1.le,hh.2⟩,(mem_faces.mp hz).2.1⟩
    simp [eq]
  apply filling_congr (linearize_continuous d N V hs hi cN inj nf fillings)
  intro z hz
  simp [e0 _ (mem_faces.mp hz).2.1]

end
end Submission.Obl.Piccirillo__linearizeBidiskDifference

open Submission.Lib.KnotTrace LeanEval.KnotTheory Set Function
open Submission.Lib.Bidisk
open Submission.Obl.Piccirillo__linearizeBidiskDifference in
theorem Submission.Piccirillo.linearizeBidiskDifference :
    ∀ (d : Plane → FourSpace) (N : Plane → Plane →L[ℝ] FourSpace) (W : ℝ × Plane → FourSpace),
      ContDiff ℝ 1 d → InjOn d disk2 → ContinuousOn N disk2 →
      (∀ p ∈ disk2, Injective ((fderiv ℝ d p).coprod (N p))) →
      ContinuousOn W (Icc (0 : ℝ) (1/2) ×ˢ disk2) →
      (∀ u ∈ circle1, W (0,u) ∉ range (fderiv ℝ d u)) →
      (∀ h ∈ Ioc (0 : ℝ) (1/2), HasNonzeroFilling (fun z => d z.1 - d z.2 - h • W (h,z.2))) →
      HasNonzeroFilling (fun z => (z.1, (((fderiv ℝ d z.2).coprod (N z.2)).inverse (W (0,z.2))).2)) :=
  Obl.Piccirillo__linearizeBidiskDifference.linearizeBidiskDifference
