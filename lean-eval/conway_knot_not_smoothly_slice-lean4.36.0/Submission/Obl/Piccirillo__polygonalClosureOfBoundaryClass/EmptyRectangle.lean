import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.QuarterClock
import Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass.StrandUniqueness
import Submission.Lib.PolygonMotion

namespace Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
open Set Function LeanEval.KnotTheory BraidClosure Lib.PolygonMotion
open Lib.DiskMeridians Lib.ClosedBraidTrace Lib.RibbonBoundary
open scoped unitInterval
noncomputable section

private def rect (x : ℝ) : PLKnot :=
  ⟨[mkR3 x 0 0,mkR3 x 0 (-1),mkR3 x 100 (-1),mkR3 x 100 0],by change 3 ≤ 4; decide⟩

private def rectSide (x : ℝ) (j : Fin 4) (u : ℝ) : R3 :=
  ![mkR3 x 0 (-u),mkR3 x (100*u) (-1),mkR3 x 100 (u-1),mkR3 x (100*(1-u)) 0] j

private theorem rect_edge (x : ℝ) (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    plCurve (rect x).vertices ((j.val:ℝ)+u) = rectSide x j u := by
  rw [pl_edge (rect x) (j.val:ℤ) _ (by push_cast; constructor <;> linarith [hu.1,hu.2]),edgeVelocity]
  fin_cases j <;> ext k <;> fin_cases k <;>
    norm_num [rectSide,vertex,rect,mkR3,PiLp.add_apply,PiLp.sub_apply,PiLp.smul_apply] <;> ring

private def plainFiber {n : ℕ} (c : ℝ) (i : Fin n) (t : ℝ) : ℂ :=
  ⟨pageRadius t-2, c*((i.val+1 : ℕ) : ℝ)⟩

private theorem plain_side {n : ℕ} (c : ℝ) (i : Fin n) (j : Fin 4) {u : ℝ} (hu : u ∈ Icc (0:ℝ) 1) :
    plainFiber c i (j.val/4+cornerClock u) = diamondFiber c u ((i.val+1:ℕ):ℝ) 0 := by
  simp only [plainFiber,pageRadius_side j hu,diamondFiber,zero_div,sub_zero,mul_one]

private theorem plain_points {n : ℕ} {K : Conf n} {p : Path K K} {c : ℝ} (pages : HasPolygonPages [] c p)
    (t : I) : ((p t).val : Set ℂ) = range (fun i : Fin n => plainFiber c i t) := by
  obtain ⟨j,u,e⟩ := angular_quarters t
  rw [pages.2 j (Or.inr rfl) u t e]
  simp_rw [e,plain_side c _ j u.2]
  exact congrArg range (funext fun i => by
    apply Complex.ext <;> simp [sideFiber,diamondFiber,standardPoint,cornerRadius])

private def plainTrack {n : ℕ} (c : ℝ) (i : Fin n) : C(ℝ,R3) where
  toFun t := point t (plainFiber c i t)
  continuous_toFun := by
    have cf : Continuous (plainFiber c i) := Complex.equivRealProdCLM.symm.continuous.comp
      ((pageRadius_continuous.sub continuous_const).prodMk continuous_const)
    have cp : Continuous phase := (continuous_subtype_val.comp phaseCircle_continuous).congr coe_phaseCircle
    exact tubePoint_continuous.comp (cp.prodMk cf)

private theorem plainTrack_shift {n : ℕ} (c : ℝ) (i : Fin n) (t : ℝ) (k : ℤ) :
    plainTrack c i (t+k) = plainTrack c i t := by
  have ph : phase (t+k) = phase t := (phase_eq_iff ..).mpr ⟨k,rfl⟩
  have pr : pageRadius (t+k) = pageRadius t := by unfold pageRadius; rw [ph]
  change tubePoint (phase (t+k)) ⟨pageRadius (t+k)-2,_⟩ = tubePoint (phase t) ⟨pageRadius t-2,_⟩
  rw [ph,pr]

private def plainStrand {n : ℕ} {K : Conf n} {p : Path K K} {c : ℝ} (pages : HasPolygonPages [] c p)
    (i : Fin n) : Strand p where
  track := plainTrack c i
  turns := 1
  positive := Nat.zero_lt_one
  periodic t := plainTrack_shift c i t 1
  firstReturn j hj hl := by omega
  onPage t k := by
    rw [plainTrack_shift]
    exact mem_image_of_mem _ (plain_points pages t ▸ mem_range_self i)

private theorem rect_motion {c : ℝ} (hc : 0 < c) :
    ∃ H : TopAmbientIsotopy, ∀ (x : ℝ) (j : Fin 4) (u : ℝ), u ∈ Icc (0:ℝ) 1 →
      H.H 1 (rectSide x j u) = tubePoint (phase (j.val/4+cornerClock u)) (diamondFiber c u x 0) := by
  obtain ⟨H,front,returns⟩ := box_isotopy (m := 1) (by norm_num) hc
  refine ⟨H,fun x j u hu => ?_⟩
  fin_cases j
  · change H.H 1 (mkR3 x 0 (-u)) = _
    rw [front _ _ _ ⟨le_rfl,zero_le_one⟩ (by linarith [hu.1]) (by linarith [hu.2])]
    simpa only [Fin.val_zero,Nat.cast_zero,zero_div,zero_add] using
      (show diamondPoint c x (-(1-0/50)) ((1-0/50)*(1+2*(-u)/1)) =
        tubePoint (phase (cornerClock u)) (diamondFiber c u x 0) from by rw [← diamond_front]; congr 1; ring)
  · change H.H 1 (mkR3 x (100*u) (-1)) = _
    rw [returns _ _ _ (Or.inr (Or.inr rfl))]
    change _ = tubePoint (phase (1/4+cornerClock u)) (diamondFiber c u x 0)
    rw [← diamond_bottom]; congr 1 <;> ring
  · change H.H 1 (mkR3 x 100 (u-1)) = _
    rw [returns _ _ _ (Or.inl rfl)]
    change _ = tubePoint (phase (2/4+cornerClock u)) (diamondFiber c u x 0)
    rw [← diamond_back]; congr 1 <;> ring
  · change H.H 1 (mkR3 x (100*(1-u)) 0) = _
    rw [returns _ _ _ (Or.inr (Or.inl rfl))]
    change _ = tubePoint (phase (3/4+cornerClock u)) (diamondFiber c u x 0)
    rw [← diamond_top]; congr 1 <;> ring

private theorem component_empty {n : ℕ} (i : Fin n) (t : ℝ) :
    Lib.OrientedBraidClosure.component ⟨n,[]⟩ i t =
      plCurve (rect (i.val+1:ℕ)).vertices (4*t) := by
  unfold Lib.OrientedBraidClosure.component
  simp only [Lib.OrientedBraidClosure.vertices,ite_true]
  congr 1
  change t*4 = 4*t
  ring

theorem empty_oriented_circuits {n : ℕ} {c : ℝ} (hc : 0 < c) {K : Conf n} {p : Path K K}
    (pages : HasPolygonPages [] c p) :
    LinkIsotopic (component p) (Lib.OrientedBraidClosure.component ⟨n,[]⟩) := by
  obtain ⟨H,hH⟩ := rect_motion hc
  apply LinkIsotopic.symm
  have move (i : Fin n) :
      Lib.OrientedBraidClosure.Carries (H.H 1) (Lib.OrientedBraidClosure.component ⟨n,[]⟩ i)
        (component p (plainStrand pages i)) := by
    refine ⟨quarterTurnClock,quarterTurnClock_period,fun t => ?_⟩
    rw [component_empty]
    change H.H 1 (plCurve (rect (i.val+1:ℕ)).vertices (4*t)) = plainTrack c i ((1:ℕ)*quarterTurnClock t)
    rw [Nat.cast_one,one_mul]
    let f (t : ℝ) := H.H 1 (plCurve (rect (i.val+1:ℕ)).vertices (4*t))
    let g (t : ℝ) := plainTrack c i (quarterTurnClock t)
    have pf : Periodic f 1 := by
      intro t
      dsimp [f]
      rw [mul_add,mul_one]
      exact congrArg (H.H 1) (pl_periodic (rect _) (4*t))
    have pg : Periodic g 1 := by
      intro t
      exact (congrArg (plainTrack c i) (quarterTurnClock_period t)).trans
        (plainTrack_shift c i (quarterTurnClock t) 1)
    have atSide (a : ℝ) (ha : a ∈ Ico (0:ℝ) 1) : f a = g a := by
      let k := ⌊4*a⌋₊
      have hi : k < 4 := (Nat.floor_lt (mul_nonneg (by norm_num) ha.1)).mpr (by norm_num; linarith [ha.2])
      let j : Fin 4 := ⟨k,hi⟩
      let u := 4*a-k
      have hu : u ∈ Ico (0:ℝ) 1 := ⟨sub_nonneg.mpr (Nat.floor_le (by linarith [ha.1])),
        by dsimp [u,k]; linarith [Nat.lt_floor_add_one (4*a)]⟩
      have he : a = (((j.val:ℤ):ℝ)+u)/4 := by dsimp [j,u]; push_cast; ring
      change H.H 1 (plCurve (rect _).vertices (4*a)) = plainTrack c i (quarterTurnClock a)
      rw [show 4*a=(j.val:ℝ)+u by dsimp [j,u]; ring,rect_edge _ j (Ico_subset_Icc_self hu),hH _ j _ (Ico_subset_Icc_self hu)]
      conv_rhs => rw [he,quarterTurnClock_edge _ hu,Int.cast_natCast]
      exact congrArg (tubePoint _) (plain_side c i j (Ico_subset_Icc_self hu)).symm
    change f t = g t
    have localEq := atSide (Int.fract t) ⟨Int.fract_nonneg _,Int.fract_lt_one _⟩
    have get (h : ℝ → R3) (per : Periodic h 1) : h (Int.fract t) = h t := by
      have e := per.sub_int_mul_eq (x := t) ⌊t⌋
      rw [mul_one] at e
      exact e
    simpa only [get f pf,get g pg] using localEq
  refine ⟨H, fun i => ⟨_,move i⟩, fun s => ?_⟩
  obtain ⟨z,hz,he⟩ := s.onPage 0 0
  obtain ⟨i, rfl⟩ := plain_points pages 0 ▸ hz
  have eq : (plainStrand pages i).track = s.track := strand_track_eq_at _ _ 0 (by
    change point 0 (plainFiber c i 0) = s.track 0
    change point 0 (plainFiber c i 0) = s.track ((0:ℝ)+0) at he
    simpa only [zero_add] using he)
  have one : s.turns = 1 := by
    by_contra h
    apply s.firstReturn 1 Nat.zero_lt_one (by have := s.positive; omega)
    rw [← eq]
    change plainTrack c i 1 = plainTrack c i 0
    have e := plainTrack_shift c i 0 1
    simpa only [Int.cast_one,zero_add] using e
  refine ⟨i,?_⟩
  have curve : component p (plainStrand pages i) = component p s := by
    funext t
    change (plainStrand pages i).track ((1:ℕ)*t) = s.track ((s.turns:ℝ)*t)
    rw [eq,one]
  exact curve ▸ move i

end
end Submission.Obl.Piccirillo__polygonalClosureOfBoundaryClass
