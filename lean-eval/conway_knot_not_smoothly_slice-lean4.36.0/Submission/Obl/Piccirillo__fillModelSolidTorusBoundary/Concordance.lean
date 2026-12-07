import Submission.Obl.Piccirillo__fillModelSolidTorusBoundary.Winding

/-! Attach a torus concordance to the inner half of the model tube. -/

noncomputable section

namespace Submission.Obl.Piccirillo__fillModelSolidTorusBoundary

open Set Function Topology LeanEval.KnotTheory Submission.Lib.PolyhedralTorus
open Submission.Lib.SolidTorusSlopes (Torus squareParam boundaryPoint IsBoundaryAction)

private def angles : Torus ≃ₜ Rim := squareParam.prodCongr squareParam

private def cylinderPoint (p : unitInterval × Torus) : tube :=
  coordinates.symm (radial (p.1, angles p.2))

private theorem continuous_cylinderPoint : Continuous cylinderPoint :=
  coordinates.symm.continuous.comp (continuous_radial.comp
    (continuous_fst.prodMk (angles.continuous.comp continuous_snd)))

private theorem depth_cylinderPoint (p : unitInterval × Torus) :
    depth (cylinderPoint p).val = p.1 := by
  rw [← coordinates_depth, cylinderPoint, Homeomorph.apply_symm_apply, norm_radial]

private theorem cylinderPoint_one (z : Torus) : cylinderPoint (1,z) = boundaryPoint z := by
  apply Subtype.ext
  change point (squareParam z.1) ((1 : ℝ) • (squareParam z.2).val) = _
  rw [one_smul]
  rfl

private theorem cylinderPoint_injective {t : unitInterval} (ht : (t : ℝ) ≠ 0) :
    Injective (fun z : Torus => cylinderPoint (t,z)) := by
  intro z w h
  have he := coordinates.symm.injective h
  apply angles.injective
  refine Prod.ext (congrArg (Prod.fst : Square × Disk → Square) he) (Subtype.ext ?_)
  exact smul_right_injective _ ht
    (congrArg (fun x : Square × Disk => x.2.val) he)

private abbrev Cylinder := unitInterval × Torus
private abbrev Inner := {x : tube // depth x.val ≤ 1/2}

private def outerRadius (t : unitInterval) : unitInterval :=
  ⟨(1 + t.val)/2, by linarith [t.property.1], by linarith [t.property.2]⟩

private def outer (p : Cylinder) : tube := cylinderPoint (outerRadius p.1, p.2)

private theorem continuous_outer : Continuous outer := by
  have ht : Continuous outerRadius := by unfold outerRadius; fun_prop
  exact continuous_cylinderPoint.comp ((ht.comp continuous_fst).prodMk continuous_snd)

private theorem depth_outer (p : Cylinder) : depth (outer p).val = (1 + p.1.val)/2 :=
  depth_cylinderPoint _

private theorem outer_injective : Injective outer := by
  rintro ⟨s,z⟩ ⟨t,w⟩ h
  have hr := congrArg (fun x : tube => depth x.val) h
  simp only [depth_outer] at hr
  have hst : s = t := Subtype.ext (by linarith)
  subst t
  have hpos : 0 < (outerRadius s).val := by dsimp [outerRadius]; linarith [s.property.1]
  exact Prod.ext rfl (cylinderPoint_injective hpos.ne' h)

/-- Disjoint union of the closed inner tube and the closed parametrized collar,
with the two copies of their common torus identified by the projection. -/
private def glueProjection : C(Inner ⊕ Cylinder, tube) :=
  ⟨Sum.elim Subtype.val outer, continuous_sumElim.mpr ⟨continuous_subtype_val, continuous_outer⟩⟩

private theorem projection_surjective : Surjective glueProjection := by
  intro x
  by_cases hx : depth x.val ≤ 1/2
  · exact ⟨.inl ⟨x,hx⟩, rfl⟩
  obtain ⟨⟨r,a⟩,ha⟩ := radial_surjective (coordinates x)
  have hr : (r : ℝ) = depth x.val := by rw [← norm_radial (r,a), ha, coordinates_depth]
  let t : unitInterval := ⟨2*r.val - 1, by linarith, by linarith [r.property.2]⟩
  have ht : outerRadius t = r := Subtype.ext (by dsimp [outerRadius,t]; ring)
  refine ⟨.inr (t,angles.symm a), ?_⟩
  change coordinates.symm (radial (outerRadius t, angles (angles.symm a))) = x
  rw [ht, angles.apply_symm_apply, ha, coordinates.symm_apply_apply]

private def onPieces (K : Cylinder ≃ₜ Cylinder) := (Homeomorph.refl Inner).sumCongr K

private theorem projection_compatible (K : Cylinder ≃ₜ Cylinder) (h₀ : ∀ z, K (0,z) = (0,z)) :
    FactorsThrough (glueProjection.comp (onPieces K : C(_, _))) glueProjection := by
  have cross (x : Inner) (p : Cylinder) (h : x.val = outer p) : K p = p := by
    have hr := x.property
    rw [h, depth_outer] at hr
    have ht : p.1 = 0 := Subtype.ext (by change p.1.val = 0; linarith [p.1.property.1])
    simpa only [← ht] using h₀ p.2
  rintro (x|p) (y|q) h
  · exact h
  · change x.val = outer (K q)
    rwa [cross x q h]
  · change outer (K p) = y.val
    rwa [cross y p h.symm]
  · change outer (K p) = outer (K q)
    rw [outer_injective h]

/-- A concordance with prescribed end values may change the radial coordinate
in the collar. It still pastes to the identity on the entire inner half. -/
theorem extend_concordance (b : Torus ≃ₜ Torus) (K : Cylinder ≃ₜ Cylinder)
    (h₀ : ∀ z, K (0,z) = (0,z)) (h₁ : ∀ z, K (1,z) = (1,b z)) :
    ∃ g : tube ≃ₜ tube, IsBoundaryAction g b ∧ ∀ x : tube, depth x.val ≤ 1/2 → g x = x := by
  have : CompactSpace tube := coordinates.symm.surjective.compactSpace coordinates.symm.continuous
  have : CompactSpace Inner := isCompact_iff_compactSpace.mp
    (isClosed_le (continuous_depth.comp continuous_subtype_val) continuous_const).isCompact
  have hq : IsQuotientMap glueProjection :=
    .of_surjective_continuous projection_surjective glueProjection.continuous
  let g := hq.lift (glueProjection.comp (onPieces K : C(_, _))) (projection_compatible K h₀)
  have hg (x) : g (glueProjection x) = glueProjection (onPieces K x) :=
    DFunLike.congr_fun (hq.lift_comp _ (projection_compatible K h₀)) x
  have h₀' (z) : K.symm (0,z) = (0,z) := K.symm_apply_eq.mpr (h₀ z).symm
  have hb : Bijective g := by
    constructor
    · intro x y he
      obtain ⟨p,rfl⟩ := projection_surjective x
      obtain ⟨q,rfl⟩ := projection_surjective y
      rw [hg,hg] at he
      have h := projection_compatible K.symm h₀' he
      change glueProjection ((onPieces K).symm (onPieces K p)) =
        glueProjection ((onPieces K).symm (onPieces K q)) at h
      simpa only [Homeomorph.symm_apply_apply] using h
    · intro x
      obtain ⟨p,rfl⟩ := projection_surjective x
      exact ⟨glueProjection ((onPieces K).symm p), by rw [hg, Homeomorph.apply_symm_apply]⟩
  refine ⟨Continuous.homeoOfEquivCompactToT2 (f := Equiv.ofBijective g hb) g.continuous, ?_, ?_⟩
  · intro z
    have ht : outerRadius 1 = 1 := Subtype.ext (by norm_num [outerRadius])
    have ho (w : Torus) : outer (1,w) = boundaryPoint w := by
      change cylinderPoint (outerRadius 1,w) = _
      rw [ht, cylinderPoint_one]
    have h := hg (.inr (1,z))
    change g (outer (1,z)) = outer (K (1,z)) at h
    change g (boundaryPoint z) = boundaryPoint (b z)
    simpa only [h₁, ho] using h
  · intro x hx
    exact hg (.inl ⟨x,hx⟩)

end Submission.Obl.Piccirillo__fillModelSolidTorusBoundary
