-- Adapted from this LOT tree, o064/x0160 at 021555a, FixedCone.lean.
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.OrbitExcision
import Submission.Obl.Weinstein__stoppedBorelMorseFiltration.BorelLift

/-! Retraction of the full signed quadratic sublevel onto its negative
representation, relative to the complement of the zero section. -/

noncomputable section

namespace Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedCone

open Submission.Obl.Weinstein__stoppedBorelMorseFiltration

open Set Topology ProjectiveCell BorelCoordinates BorelLift CellHomology MorseFiltration OrbitExcision
open Submission.Lib.FiniteMorseApproximation (State)

variable {b c d N : ℕ}
variable {E F G J : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℂ G]
  [NormedAddCommGroup J] [NormedSpace ℂ J]
variable (r : (Fin b → ℝ) ≃L[ℝ] E × F) (s : (Fin c → ℂ) ≃L[ℂ] G × J)
  (e : G ≃L[ℂ] Coord d)

def cone : Set (State b c) := {v |
  ‖(r v.1).2‖^2 + ‖(s v.2).2‖^2 ≤ ‖(r v.1).1‖^2 + ‖(s v.2).1‖^2}

private def down : C(State b c,E × Coord d) where
  toFun v := ((r v.1).1,e (s v.2).1)
  continuous_toFun := by fun_prop

private def up : C(E × Coord d,State b c) where
  toFun v := (r.symm (v.1,0),s.symm (e.symm v.2,0))
  continuous_toFun := by fun_prop

private def scale : C(unitInterval × State b c,State b c) where
  toFun z := (r.symm ((r z.2.1).1,z.1.val • (r z.2.1).2),
    s.symm ((s z.2.2).1,(z.1.val : ℂ) • (s z.2.2).2))
  continuous_toFun := by fun_prop

theorem stable (z : ℂ) (hz : ‖z‖ = 1) (v : State b c) (hv : v ∈ cone r s) :
    BorelLift.rotate z v ∈ cone r s := by
  simpa [cone,BorelLift.rotate,norm_smul,hz] using hv

private theorem down_eqv (z : ℂ) (v : State b c) :
    down r s e (BorelLift.rotate z v) = BorelLift.rotate z (down r s e v) := by
  simp [down,BorelLift.rotate]

private theorem up_eqv (z : ℂ) (v : E × Coord d) :
    up r s e (BorelLift.rotate z v) = BorelLift.rotate z (up r s e v) := by
  apply Prod.ext
  · rfl
  apply s.injective
  simp [up,BorelLift.rotate]

private theorem scale_eqv (t : unitInterval) (z : ℂ) (v : State b c) :
    scale r s (t,BorelLift.rotate z v) = BorelLift.rotate z (scale r s (t,v)) := by
  apply Prod.ext
  · rfl
  apply s.injective
  simp [scale,BorelLift.rotate]
  exact smul_comm ..

private theorem scale_cone (t : unitInterval) {v : State b c} (hv : v ∈ cone r s) :
    scale r s (t,v) ∈ cone r s := by
  simp only [cone,mem_ofPred_eq] at hv
  have hr := mul_le_of_le_one_left (norm_nonneg (r v.1).2) t.property.2
  have hs := mul_le_of_le_one_left (norm_nonneg (s v.2).2) t.property.2
  simp only [cone,mem_ofPred_eq,scale,ContinuousMap.coe_mk,ContinuousLinearEquiv.apply_symm_apply,
    norm_smul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg t.property.1]
  exact (add_le_add (pow_le_pow_left₀ (mul_nonneg t.property.1 (norm_nonneg _)) hr 2)
    (pow_le_pow_left₀ (mul_nonneg t.property.1 (norm_nonneg _)) hs 2)).trans hv

private theorem down_zero {v : State b c} (hv : v ∈ cone r s) :
    down r s e v = 0 ↔ v = 0 := by
  constructor
  · intro h
    have h₁ : (r v.1).1 = 0 := congrArg Prod.fst h
    have he : e (s v.2).1 = 0 := congrArg Prod.snd h
    have h₂ := e.map_eq_zero_iff.mp he
    simp only [cone,mem_ofPred_eq] at hv
    simp [h₁,h₂] at hv
    have h₃ : (r v.1).2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(s v.2).2‖,sq_nonneg ‖(r v.1).2‖,norm_nonneg (s v.2).2,norm_nonneg (r v.1).2])
    have h₄ : (s v.2).2 = 0 := norm_eq_zero.mp (by nlinarith [sq_nonneg ‖(s v.2).2‖,sq_nonneg ‖(r v.1).2‖,norm_nonneg (s v.2).2,norm_nonneg (r v.1).2])
    exact Prod.ext (r.map_eq_zero_iff.mp (Prod.ext h₁ h₃)) (s.map_eq_zero_iff.mp (Prod.ext h₂ h₄))
  · rintro rfl
    simp [down]

private theorem down_up (v : E × Coord d) : down r s e (up r s e v) = v := by
  simp [down,up]

private theorem down_scale (t : unitInterval) (v : State b c) :
    down r s e (scale r s (t,v)) = down r s e v := by simp [down,scale]

private theorem up_cone (v : E × Coord d) : up r s e v ∈ cone r s := by
  simp [up,cone]
  positivity

private theorem scale_zero (v : State b c) : scale r s (0,v) = up r s e (down r s e v) := by simp [scale,up,down]
private theorem scale_one (v : State b c) : scale r s (1,v) = v := by simp [scale]


private def map {E₁ E₂ V₁ V₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] (f : C(E₁ × V₁,E₂ × V₂))
    (hf : ∀ z : ℂ, ‖z‖ = 1 → ∀ v, f (rotate z v) = rotate z (f v)) :
    C(Space E₁ V₁ W,Space E₂ V₂ W) :=
  (lift W (f.comp (ContinuousMap.snd : C(Unit × (E₁ × V₁),E₁ × V₁))) (fun _ => hf)).comp
    ((ContinuousMap.const _ ()).prodMk (.id _))

private theorem map_project {E₁ E₂ V₁ V₂ : Type*} [TopologicalSpace E₁] [TopologicalSpace E₂]
    [NormedAddCommGroup V₁] [NormedSpace ℂ V₁] [NormedAddCommGroup V₂] [NormedSpace ℂ V₂]
    (W : Type*) [NormedAddCommGroup W] [NormedSpace ℂ W] (f : C(E₁ × V₁,E₂ × V₂)) (hf)
    (v : E₁ × V₁) (w : AuxSphere W) :
    map W f hf (project E₁ V₁ W (v,w)) = project E₂ V₂ W (f v,w) :=
  lift_project (f.comp (ContinuousMap.snd : C(Unit × (E₁ × V₁),E₁ × V₁))) (fun _ => hf) () v w

omit [NormedSpace ℝ E] in
private theorem normal_project (v : E × Coord d) (w : AuxSphere (Coord N)) :
    project E (Coord d) (Coord N) (v,w) ∈ normalExit (Coord d) (Coord N) E ↔ v ≠ 0 := by
  change (v.1 ≠ 0 ∨ (line v.2 w.val (aux_ne w)).val ∈ normalNonzero (Coord d) (Coord N)) ↔ v ≠ 0
  rw [show (line v.2 w.val (aux_ne w)).val ∈ normalNonzero (Coord d) (Coord N) ↔ v.2 ≠ 0 from
    normalNonzero_mk _ _ (v.2,w.val) _]
  exact ⟨fun h he => h.elim (fun hn => hn (congrArg Prod.fst he)) (fun hn => hn (congrArg Prod.snd he)),
    fun h => or_iff_not_imp_left.mpr fun he hs => h (Prod.ext (not_not.mp he) hs)⟩

private theorem zero_stable (z : ℂ) (_ : ‖z‖ = 1) (v : State b c) (hv : v ∈ ({0} : Set _)) :
    rotate z v ∈ ({0} : Set _) := by
  obtain rfl : v = 0 := hv
  simp [rotate]

private theorem pair_of_retract {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (p : C(X,Y)) (i : C(Y,X)) {U A : Set X} {B : Set Y} (k : ℕ)
    (pa : MapsTo p A B) (iu : MapsTo i univ U) (ia : MapsTo i B A)
    (pi_eq : p.comp i = ContinuousMap.id Y) (H : (i.comp p).Homotopy (.id X))
    (hU : ∀ t x, x ∈ U → H (t,x) ∈ U) (hA : ∀ t x, x ∈ A → H (t,x) ∈ A) :
    Same U A univ B (k+1) := by
  let G' := (ContinuousMap.Homotopy.refl (ContinuousMap.id Y)).cast rfl pi_eq.symm
  have pu : MapsTo p U univ := fun _ _ => trivial
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩⟩
  · exact Submission.Lib.IsolatedRampIndex.Prism.exact_of_retraction i p iu ia pu pa G'
      (fun _ _ _ => trivial) (fun _ _ h => h) k
  · exact Submission.Lib.IsolatedRampIndex.Prism.exact_of_retraction p i pu pa iu ia H.symm
      (fun t x hx => hU (unitInterval.symm t) x hx) (fun t x hx => hA (unitInterval.symm t) x hx) k
  · exact rank_retract i p iu ia pu pa G' (fun _ _ _ => trivial) (fun _ _ h => h)
  · exact rank_retract p i pu pa iu ia H.symm (fun t x hx => hU (unitInterval.symm t) x hx) (fun t x hx => hA (unitInterval.symm t) x hx)

include e in
set_option maxHeartbeats 650000 in
/-- In the standard finite Borel presentation, the entire quadratic critical
sublevel relative to its puncture retracts to the punctured negative bundle. -/
theorem quadratic_pair (N k : ℕ) :
    let W := Coord N
    let U := block W (cone r s)
    let O := block W ({0} : Set (State b c))
    Same U (U \ O) univ (normalExit (Coord d) W E) (k+1) := by
  let W := Coord N
  let X := Space (Fin b → ℝ) (Coord c) W
  let Y := Space E (Coord d) W
  let U := block W (cone r s)
  let O := block W ({0} : Set (State b c))
  let A := normalExit (Coord d) W E
  let p : C(X,Y) := map W (down r s e) (fun z _ => down_eqv r s e z)
  let i : C(Y,X) := map W (up r s e) (fun z _ => up_eqv r s e z)
  let L := lift W (scale r s) (fun t z _ => scale_eqv r s t z)
  let proj := project (Fin b → ℝ) (Coord c) W
  let neg := project E (Coord d) W
  have hp (v : State b c) (w : AuxSphere W) : p (proj (v,w)) = neg (down r s e v,w) :=
    map_project ..
  have hi (v : E × Coord d) (w : AuxSphere W) : i (neg (v,w)) = proj (up r s e v,w) :=
    map_project ..
  have hl (t : unitInterval) (v : State b c) (w : AuxSphere W) :
      L (t,proj (v,w)) = proj (scale r s (t,v),w) := lift_project ..
  have hu (v : State b c) (w : AuxSphere W) : proj (v,w) ∈ U ↔ v ∈ cone r s :=
    BorelLift.project_mem (stable r s) v w
  have ho (v : State b c) (w : AuxSphere W) : proj (v,w) ∈ O ↔ v = 0 :=
    BorelLift.project_mem zero_stable v w
  have ha (v : E × Coord d) (w : AuxSphere W) : neg (v,w) ∈ A ↔ v ≠ 0 := normal_project v w
  have pi_eq : p.comp i = ContinuousMap.id Y := by
    apply ContinuousMap.ext
    intro y
    obtain ⟨⟨v,w⟩,rfl⟩ := (project_open (E := E) (V := Coord d) (W := W)).surjective y
    change p (i (neg (v,w))) = neg (v,w)
    rw [hi,hp,down_up]
  let H : (i.comp p).Homotopy (.id X) := {
    toContinuousMap := L
    map_zero_left := by
      intro x
      obtain ⟨⟨v,w⟩,rfl⟩ := (project_open (E := Fin b → ℝ) (V := Coord c) (W := W)).surjective x
      change L (0,proj (v,w)) = i (p (proj (v,w)))
      rw [hl,scale_zero r s e,hp,hi]
    map_one_left := by
      intro x
      obtain ⟨⟨v,w⟩,rfl⟩ := (project_open (E := Fin b → ℝ) (V := Coord c) (W := W)).surjective x
      change L (1,proj (v,w)) = proj (v,w)
      rw [hl,scale_one] }
  have pa : MapsTo p (U \ O) A := by
    intro x hx
    obtain ⟨⟨v,w⟩,rfl⟩ := (project_open (E := Fin b → ℝ) (V := Coord c) (W := W)).surjective x
    rw [hp,ha]
    exact mt (down_zero r s e ((hu v w).mp hx.1)).mp (mt (ho v w).mpr hx.2)
  have iu : MapsTo i univ U := by
    intro y _
    obtain ⟨⟨v,w⟩,rfl⟩ := (project_open (E := E) (V := Coord d) (W := W)).surjective y
    rw [hi,hu]
    exact up_cone r s e v
  have ia : MapsTo i A (U \ O) := by
    intro y hy
    refine ⟨iu (mem_univ y),?_⟩
    obtain ⟨⟨v,w⟩,rfl⟩ := (project_open (E := E) (V := Coord d) (W := W)).surjective y
    rw [hi,ho]
    intro he
    apply (ha v w).mp hy
    rw [← down_up r s e v,he]
    simp [down]
  have hU (t : unitInterval) (x : X) (hx : x ∈ U) : H (t,x) ∈ U := by
    obtain ⟨⟨v,w⟩,rfl⟩ := (project_open (E := Fin b → ℝ) (V := Coord c) (W := W)).surjective x
    change L (t,proj (v,w)) ∈ U
    rw [hl,hu]
    exact scale_cone r s t ((hu v w).mp hx)
  have hA (t : unitInterval) (x : X) (hx : x ∈ U \ O) : H (t,x) ∈ U \ O := by
    refine ⟨hU t x hx.1,?_⟩
    obtain ⟨⟨v,w⟩,rfl⟩ := (project_open (E := Fin b → ℝ) (V := Coord c) (W := W)).surjective x
    change L (t,proj (v,w)) ∉ O
    rw [hl,ho]
    intro he
    have he' := down_scale r s e t v
    rw [he] at he'
    apply hx.2
    apply (ho v w).mpr
    apply (down_zero r s e ((hu v w).mp hx.1)).mp
    simpa [down] using he'.symm
  exact pair_of_retract p i k pa iu ia pi_eq H hU hA

end Submission.Obl.Weinstein__fixedBorelOrbitCriticalGroups.FixedCone
