-- Adapted from this LOT tree, o014 (x0096, x0043), f1bea47, Submission/Obl/Piccirillo__vertexMovesOfTopEquivalence/RealizedRays.lean.
import Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression.RealizedHeight

/-! Parametrized physical join intervals on a lifted realization. Positive
derivative in the marked radial direction implies strict monotonicity of
the smoothed height on each whole closed middle band. -/

noncomputable section
namespace Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
namespace RealizedRadial

open Set Function Filter Topology Geometry LeanEval.KnotTheory
open Submission.Lib.LiftedPolyhedra (LiftedCells)
open Submission.Lib.LiftedPolyhedra.MarkedWeights
open scoped ContDiff

variable {Y ι : Type*} [TopologicalSpace Y] {q : Y → R3} {T : SimplicialComplex ℝ R3}
  (F : LiftedCells q T ι) [Fintype ι] [Fintype F.vertices] [DecidableEq F.vertices]
  {χ : R3 ≃ₜ R3} (C : SimplexCoordinates T χ) (M : Finset F.vertices)

/-- The whole parameter line is clamped to the closed join interval. -/
def ray (z : body F.faces) (mixed : mass M z.val ∈ Ioo (0:ℝ) 1) (t : ℝ) : body F.faces := by
  let u := projIcc (0:ℝ) 1 zero_le_one t
  refine ⟨shift M u.val z.val,?_⟩
  obtain ⟨i,zi⟩ := has_carrier F z
  exact mem_iUnion₂.mpr ⟨_,F.in_faces.mpr ⟨i,rfl⟩,shift_mem zi mixed u.property⟩

theorem ray_on (z : body F.faces) (mixed : mass M z.val ∈ Ioo (0:ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc 0 1) : (ray F M z mixed t).val = shift M t z.val := by
  change shift M (projIcc 0 1 zero_le_one t).val z.val = _
  rw [projIcc_of_mem _ ht]

theorem ray_continuous (z : body F.faces) (mixed : mass M z.val ∈ Ioo (0:ℝ) 1) : Continuous (ray F M z mixed) :=
  (continuous_shift M (fun _ : ℝ => z.val) (fun t : ℝ => (projIcc 0 1 zero_le_one t).val)
    continuous_const (continuous_subtype_val.comp (continuous_projIcc (h := (zero_le_one : (0:ℝ) ≤ 1)))) (fun _ => body_simplex z.property)
    (fun _ => mixed)).subtype_mk _

theorem pos_ray (z : body F.faces) (mixed : mass M z.val ∈ Ioo (0:ℝ) 1) {t : ℝ}
    (ht : t ∈ Icc 0 1) :
    position F (ray F M z mixed t).val = AffineMap.lineMap (markedPoint F Mᶜ z.val) (markedPoint F M z.val) t := by
  rw [ray_on F M z mixed ht]
  simp only [position,markedPoint,shift,LinearMap.map_add,map_smul,AffineMap.lineMap_apply_module]
  exact add_comm ..

private theorem project_fixed {i : ι} {v : F.vertices → ℝ} (vi : v ∈ face (F.lifts i))
    (mixed : mass M v ∈ Ioo (0:ℝ) 1) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    project M (shift M t v) = project M v := by
  simpa only [shift,one_smul,sub_self,zero_smul,add_zero] using shift_shift vi mixed ht 1

theorem velocity_ray (z : body F.faces) (mixed : mass M z.val ∈ Ioo (0:ℝ) 1) (i : ι)
    (zi : z.val ∈ face (F.lifts i)) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    let u := ray F M z mixed t
    velocity F C M u = (1-t) • fderiv ℝ (C.branch ⟨F.simplex i,F.cell i⟩) (position F u.val)
      (markedPoint F M z.val-markedPoint F Mᶜ z.val) := by
  intro u
  have formula : u.val = shift M t z.val := ray_on F M z mixed (Ioo_subset_Icc_self ht)
  have ui : u.val ∈ face (F.lifts i) := formula.symm ▸ shift_mem zi mixed (Ioo_subset_Icc_self ht)
  have massU : mass M u.val = t := formula ▸ mass_shift zi.1 mixed.1 t
  rw [velocity_on F C M u i ui (ht.1.trans_eq massU.symm),← ContinuousLinearMap.map_smul]
  congr 1
  have P : markedPoint F M u.val = markedPoint F M z.val :=
    congrArg (position F) (formula ▸ project_fixed F M zi mixed ht)
  rw [P,pos_ray F M z mixed (Ioo_subset_Icc_self ht),AffineMap.lineMap_apply_module,smul_sub]
  simp only [sub_smul,one_smul]
  abel

/-- A smooth height with positive radial derivative increases along each
join fiber, including between different physical smooth chart germs. -/
theorem strictMono_ray (e : body F.faces ≃ₜ F.space)
    (coords : ∀ w : body F.faces, q (e w).val = position F w.val)
    {g : Y → ℝ} (cg : ContinuousOn g F.space)
    (slope : ∀ w : body F.faces, mass M w.val ∈ Icc (1/4:ℝ) (3/4) →
      ∃ H : R3 → ℝ, DifferentiableAt ℝ H (χ (q (e w).val)) ∧ g =ᶠ[𝓝 (e w).val] H ∘ (χ ∘ q) ∧
        0 < fderiv ℝ H (χ (q (e w).val)) (velocity F C M w)) (z : body F.faces)
    (mixed : mass M z.val ∈ Ioo (0:ℝ) 1) :
    StrictMonoOn (fun t => g (e (ray F M z mixed t)).val) (Icc (1/4:ℝ) (3/4)) := by
  let u := ray F M z mixed
  have cu := ray_continuous F M z mixed
  let y (t : ℝ) := (e (u t)).val
  have cy : Continuous y := continuous_subtype_val.comp (e.continuous.comp cu)
  apply strictMonoOn_of_deriv_pos (convex_Icc ..) (cg.comp_continuous cy (fun t => (e (u t)).property)).continuousOn
  intro t inner
  have between : t ∈ Ioo (1/4:ℝ) (3/4) := interior_Icc.subset inner
  have ht : t ∈ Ioo (0:ℝ) 1 := ⟨by linarith [between.1],by linarith [between.2]⟩
  obtain ⟨i,zi⟩ := has_carrier F z
  let s : T.faces := ⟨F.simplex i,F.cell i⟩
  let P := markedPoint F M z.val
  let Q := markedPoint F Mᶜ z.val
  let l := AffineMap.lineMap (k := ℝ) Q P
  have chart (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : l v ∈ F.hull i := by
    rw [← pos_ray F M z mixed hv]
    exact in_hull F (ray_on F M z mixed hv ▸ shift_mem zi mixed hv)
  have physical (v : ℝ) (hv : v ∈ Icc (0:ℝ) 1) : q (y v) = l v :=
    (coords _).trans (pos_ray F M z mixed hv)
  have mt : mass M (u t).val = t :=
    ray_on F M z mixed (Ioo_subset_Icc_self ht) ▸ mass_shift zi.1 mixed.1 t
  obtain ⟨H,dH,rep,bound⟩ := slope (u t) (mt.symm ▸ Ioo_subset_Icc_self between)
  have x := physical t (Ioo_subset_Icc_self ht)
  have hx := chart t (Ioo_subset_Icc_self ht)
  have which : χ (q (y t)) = C.branch s (l t) := (congrArg χ x).trans (C.agrees s hx)
  have dL : HasDerivAt l (P-Q) t := AffineMap.hasDerivAt_lineMap
  have dB := ((C.smooth s _ hx).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt t dL
  have dphys : HasFDerivAt H (fderiv ℝ H (χ (q (y t)))) (C.branch s (l t)) := which ▸ dH.hasFDerivAt
  have dg := dphys.comp_hasDerivAt t dB
  have form : (fun v => g (y v)) =ᶠ[𝓝 t] H ∘ C.branch s ∘ l := by
    filter_upwards [(cy.tendsto t).eventually rep,isOpen_Ioo.mem_nhds ht] with v gv hv
    have hvc := Ioo_subset_Icc_self hv
    exact gv.trans (congrArg H ((congrArg χ (physical v hvc)).trans (C.agrees s (chart v hvc))))
  have dz := (dg.congr_of_eventuallyEq form).deriv
  change 0 < deriv (fun v => g (y v)) t
  rw [dz]
  have vel := velocity_ray F C M z mixed i zi ht
  change 0 < fderiv ℝ H (χ (q (y t))) (velocity F C M (u t)) at bound
  rw [vel,pos_ray F M z mixed (Ioo_subset_Icc_self ht),map_smul,smul_eq_mul] at bound
  exact (mul_pos_iff_of_pos_left (sub_pos.mpr ht.2)).mp bound

end RealizedRadial
end Submission.Obl.Piccirillo__finitePLHomeomorphOfCompactPolygonPair.Compression
