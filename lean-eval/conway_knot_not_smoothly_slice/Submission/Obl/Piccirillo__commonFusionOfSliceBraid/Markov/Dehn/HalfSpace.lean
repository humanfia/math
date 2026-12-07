import Submission.Lib.LiftedPolyhedra

namespace Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower

open Set Topology LeanEval.KnotTheory Lib.LiftedPolyhedra Lib.LiftedPolyhedra.MarkedWeights

abbrev DiskPlane := EuclideanSpace ℝ (Fin 2)

/-- Split a nonzero affine height into its signed normal coordinate and two
planar coordinates. Positive height is sent to the negative half-space. -/
theorem height_coordinates (L : R3 →L[ℝ] ℝ) (ne : L ≠ 0) (c : ℝ) :
    ∃ e : R3 ≃ₜ ℝ × DiskPlane, ∀ x, (e x).1 = c - L x := by
  have lne : L.toLinearMap ≠ 0 := fun e => ne (ContinuousLinearMap.ext (fun x => LinearMap.congr_fun e x))
  obtain ⟨u,hu⟩ := LinearMap.surjective lne 1
  change L u = 1 at hu
  let K := L.ker
  let p (x : R3) : K := ⟨x-L x • u,by change L (x-L x • u) = 0; simp [hu]⟩
  have cp : Continuous p := (continuous_id.sub (L.continuous.smul continuous_const)).subtype_mk _
  let e : R3 ≃ₜ ℝ × K :=
    { toFun := fun x => (c-L x,p x)
      invFun := fun z => z.2.val + (c-z.1) • u
      left_inv := by intro x; change x-L x • u + (c-(c-L x)) • u = x; simp
      right_inv := by
        rintro ⟨d,k⟩
        have lk : L k.val = 0 := k.property
        have hval : L (k.val + (c-d) • u) = c-d := by simp [lk,hu]
        apply Prod.ext
        · change c-L (k.val+(c-d) • u) = d
          rw [hval]; ring
        · apply Subtype.ext
          change k.val + (c-d) • u - L (k.val+(c-d) • u) • u = k.val
          rw [hval,add_sub_cancel_right]
      continuous_toFun := (continuous_const.sub L.continuous).prodMk cp
      continuous_invFun := (continuous_subtype_val.comp continuous_snd).add
        ((continuous_const.sub continuous_fst).smul continuous_const) }
  have total : Module.finrank ℝ R3 = 3 := by simp [R3]
  have kerDim : Module.finrank ℝ K = 2 := by
    have dim : Module.finrank ℝ K + 1 = 3 := (Module.Dual.finrank_ker_add_one_of_ne_zero lne).trans total
    omega
  let P : K ≃L[ℝ] DiskPlane := ContinuousLinearEquiv.ofFinrankEq (by simpa [DiskPlane] using kerDim)
  exact ⟨e.trans ((Homeomorph.refl ℝ).prodCongr P.toHomeomorph), fun _ => rfl⟩

/-- Normalize the local affine half-space supplied by the lifted neighborhood
to a fixed boundary plane. -/
theorem normalized_halfspaces {Y : Type*} [TopologicalSpace Y] {V : Set Y}
    (flat : HasHalfSpaceCharts V) {x : Y} (hx : x ∈ frontier V) :
    ∃ e : OpenPartialHomeomorph Y (ℝ × DiskPlane), x ∈ e.source ∧ ∀ y ∈ e.source,
      (y ∈ V ↔ (e y).1 ≤ 0) ∧ (y ∈ frontier V ↔ (e y).1 = 0) := by
  obtain ⟨a,L,c,ne,src,models⟩ := flat x hx
  obtain ⟨k,first⟩ := height_coordinates L ne c
  refine ⟨a.transHomeomorph k,src,fun y hy => ?_⟩
  change (_ ↔ (k (a y)).1 ≤ 0) ∧ (_ ↔ (k (a y)).1 = 0)
  rw [first]
  exact ⟨(models y hy).1.trans sub_nonpos.symm,(models y hy).2.trans (eq_comm.trans sub_eq_zero.symm)⟩

/-- Reparametrize a compact collar by all real normal coordinates, with the
zero section fixed pointwise. The positive side is the closed region. -/
theorem real_bicollar {Y : Type*} [TopologicalSpace Y] {S U : Set Y} (N : CollaredNeighborhood S U) :
    ∃ b : C(frontier N.carrier × ℝ,Y), IsOpenEmbedding b ∧ (∀ z, b (z,0) = z.val) ∧
      ∀ z t, b (z,t) ∈ N.carrier ↔ 0 ≤ t := by
  classical
  let f (t : ℝ) : Ioo (0:ℝ) 1 := ⟨Real.sigmoid t,Real.range_sigmoid ▸ mem_range_self t⟩
  have strict : StrictMono f := fun _ _ lt => Real.sigmoid_strictMono lt
  have onto : Function.Surjective f := by
    intro u
    obtain ⟨t,ht⟩ := (show u.val ∈ range Real.sigmoid from Real.range_sigmoid.symm ▸ u.property)
    exact ⟨t,Subtype.ext ht⟩
  let e := (strict.orderIsoOfSurjective f onto).toHomeomorph
  let j := ((Homeomorph.refl (frontier N.carrier)).prodCongr e).trans N.collar
  let b : C(frontier N.carrier × ℝ,Y) := ⟨fun w => (j w).val,continuous_subtype_val.comp j.continuous⟩
  have zero : e 0 = ⟨1/2,by constructor <;> norm_num⟩ := Subtype.ext (by
    change Real.sigmoid 0 = 1/2; rw [Real.sigmoid_zero,one_div])
  refine ⟨b,N.collarOpen.isOpenEmbedding_subtypeVal.comp j.isOpenEmbedding,fun z => ?_,fun z t => ?_⟩
  · change (N.collar (z,e 0)).val = z.val
    rw [zero,N.collarAt]
  · change (N.collar (z,e t)).val ∈ N.carrier ↔ 0 ≤ t
    rw [N.collarSide]
    change 1/2 ≤ Real.sigmoid t ↔ 0 ≤ t
    simpa [Real.sigmoid_zero,one_div] using (Real.sigmoid_strictMono.le_iff_le (a := 0) (b := t))

end Submission.Obl.Piccirillo__commonFusionOfSliceBraid.PolygonClocks.DiskTower
