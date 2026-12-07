import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.HeightRanks
import Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.RepeatedPlanes

namespace Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame

open LeanEval.KnotTheory Set Function AffineMap Submission.Lib.GridMoveCalculus

private def blend (t : unitInterval) (a b : ℝ) := (1-t.val)*a+t.val*b

private theorem blend_lt_both (t : unitInterval) {a b c d : ℝ} (ab : a<b) (cd : c<d) :
    blend t a c < blend t b d := by
  rcases t.property.1.eq_or_lt with e|ht
  · simpa [blend,← e] using ab
  · exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left ab.le (sub_nonneg.mpr t.property.2))
      (mul_lt_mul_of_pos_left cd ht)

variable {V : Type*} [Fintype V] [Nonempty V] (A : SliceFrame V) (Q : Configuration V)
  (same : Q.next = A.cycle.next) (neg : A.normal depthAxis < 0) (reg : Injective (Q.score A.normal))
  (orders : ∀ v w, A.normal (A.pos v) < A.normal (A.pos w) →
    A.normal (Q.pos v) < A.normal (Q.pos w))
  (embedded : ∀ t : unitInterval, let p := fun v => lineMap (A.pos v) (Q.pos v) t.val
    Injective (fun z : V × Ico (0:ℝ) 1 => lineMap (p z.1) (p (Q.next z.1)) z.2.val))

private noncomputable abbrev target := Q.read A.normal neg reg

private noncomputable def initialPlanes := A.configuration.planes A.normal (Q.order A.normal)

include orders in
private theorem initial_mono : Monotone (initialPlanes A Q) :=
  HeightRanks.planes_mono _ (HeightRanks.monotone_sorted (e := Q.order A.normal)
    (s := A.configuration.score A.normal) (fun v w lt => Q.refines _ _ _ (orders v w lt)))

private theorem source_at (v : V) : initialPlanes A Q ((Q.order A.normal v).val) = A.normal (A.pos v) :=
  A.configuration.at_rank A.normal _ v

private noncomputable def opening : WallMovie V unitInterval where
  cycle := (target A Q neg reg).cycle
  point t v := lineMap (A.pos v) (Q.pos v) t.val
  continuous_point _ := lineMap_continuous.comp continuous_subtype_val
  normal _ := A.normal
  continuous_normal := continuous_const
  transverse _ := A.transverse
  embedded := embedded
  height t j := blend t (initialPlanes A Q j) ((target A Q neg reg).height j)
  continuous_height _ := by unfold blend; fun_prop
  monotone t i j ij := add_le_add (mul_le_mul_of_nonneg_left (initial_mono A Q orders ij) (sub_nonneg.mpr t.property.2))
    (mul_le_mul_of_nonneg_left ((target A Q neg reg).increasing.monotone ij) t.property.1)
  at_vertex t v := by
    change blend t (initialPlanes A Q ((Q.order A.normal v).val)) (Q.planes A.normal _ ((Q.order A.normal v).val)) = _
    simp [source_at,Q.at_rank,blend,lineMap_apply_module]
  sloped t v := by
    have s : A.normal (A.pos (Q.next v)) ≠ A.normal (A.pos v) := by
      rw [same,← A.at_vertex,← A.at_vertex]
      exact A.increasing.injective.ne (A.cycle.sloped _)
    simp only [lineMap_apply_module,map_add,map_smul,smul_eq_mul]
    rcases lt_or_gt_of_ne s with lt|gt
    · exact (blend_lt_both t lt (orders _ _ lt)).ne
    · exact (blend_lt_both t gt (orders _ _ gt)).ne'

private theorem opening_regular (t : unitInterval) (ht : t ∈ Ioi (0 : unitInterval)) :
    StrictMono ((opening A Q same neg reg orders embedded).height t) := by
  intro i j lt
  exact add_lt_add_of_le_of_lt (mul_le_mul_of_nonneg_left (initial_mono A Q orders lt.le) (sub_nonneg.mpr t.property.2))
    (mul_lt_mul_of_pos_left ((target A Q neg reg).increasing lt) ht)

include same orders embedded in
/-- Open initially tied vertex heights along a small physical perturbation.
The old strict inequalities must hold at the new positions. -/
theorem compatible_perturbation : A.Compatible (Q.read A.normal neg reg) := by
  let F := opening A Q same neg reg orders embedded
  let good := opening_regular A Q same neg reg orders embedded
  let z := initialPlanes A Q
  obtain ⟨B,L,ab,cyc,pos,norm,levels⟩ := HeightRanks.stationary_limit A z (initial_mono A Q orders)
    (HeightRanks.planes_unbounded _ _) (fun v => ⟨_,source_at A Q v⟩)
  have meet : (0:unitInterval) ∈ closure (Ioi (0:unitInterval)) := by
    rw [closure_Ioi' (show (Ioi (0:unitInterval)).Nonempty from ⟨1,(show (0:unitInterval)<1 from zero_lt_one)⟩)]
    exact (show (0:unitInterval) ≤ 0 from le_rfl)
  let : PreconnectedSpace (Ioi (0:unitInterval)) := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Ioi
  let finish : Ioi (0:unitInterval) := ⟨1,(show (0:unitInterval)<1 from zero_lt_one)⟩
  have at_source : L.family.point 0=F.point 0 := by
    funext v
    change B.pos v=lineMap (A.pos v) (Q.pos v) (0:ℝ)
    rw [pos,lineMap_apply_zero]
  have dir : L.family.normal 0=F.normal 0 := by
    change (1-(0:ℝ)) • L.normal+(0:ℝ) • B.normal=A.normal
    simp [norm]
  have planes : L.family.height 0=F.height 0 := by
    funext j
    change (1-(0:ℝ))*L.height j+0*B.height j = (1-(0:ℝ))*z j+0*_
    simp [levels]
  have h := L.family.join F _ _ L.regular good meet meet (cyc.trans same.symm) at_source dir planes finish finish
  have leftEnd : ((L.family.on _ L.regular).frame finish) = B := by
    apply ext (A := (L.family.on _ L.regular).frame finish) (B := B) rfl rfl
    · change (1-(1:ℝ)) • L.normal + (1:ℝ) • B.normal = _
      simp
    · funext j
      change (1-(1:ℝ))*L.height j+1*B.height j=_
      simp
  have rightEnd : ((F.on _ good).frame finish)=Q.read A.normal neg reg := by
    refine ext (A := (F.on _ good).frame finish) (B := Q.read A.normal neg reg) rfl ?_ rfl ?_
    · funext v
      change lineMap (A.pos v) (Q.pos v) (1:ℝ)=Q.pos v
      exact lineMap_apply_one _ _
    · funext j
      change (1-(1:ℝ))*z j+1*_ = _
      simp
  rw [leftEnd,rightEnd] at h
  exact ab.trans h

end Submission.Obl.Piccirillo__gridMovesOfPolygonMoves.SliceFrame
