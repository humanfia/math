import Submission.Obl.Piccirillo__rankOneOfSliceBraid.ArcFollowing
import Submission.Obl.Piccirillo__rankOneOfSliceBraid.PermutationPaths

namespace Submission.Obl.Piccirillo__rankOneOfSliceBraid.BraidingEdge

open Set Function Equiv Equiv.Perm LeanEval.KnotTheory
open Lib.PolygonMotion Lib.RibbonBoundary
open SpatialBands.Circuit
open scoped unitInterval

noncomputable section

variable {κ : Type*} [Finite κ] (p : Perm κ) (f : κ → ℝ → R3)

abbrev CircuitIndex (p : Perm κ) := Quotient (SameCycle.setoid p)

theorem length_eq_of_cycle {a b : κ} (h : p.SameCycle a b) : length p b = length p a := by
  obtain ⟨j,e⟩ := h.exists_nat_pow_eq
  rw [←e]
  change minimalPeriod p ((p^j) a) = _
  rw [Perm.coe_pow]
  exact minimalPeriod_apply_iterate (p.injective.mem_periodicPts a) j

theorem circuit_translate {a b : κ} (h : p.SameCycle a b) :
    ∃ c : ℝ, ∀ t, loop p f b t = loop p f a (t+c) := by
  have len := length_eq_of_cycle p h
  obtain ⟨j,e⟩ := h
  have pos : 0 < (length p a : ℝ) := Nat.cast_pos.mpr (length_pos p a)
  refine ⟨(j:ℝ)/length p a,fun t => ?_⟩
  rw [loop,loop,len,show (t+(j:ℝ)/length p a)*length p a = t*length p a+j by field_simp,walk_shift,e]

def circuitCurve (join : ∀ e, f e 1 = f (p e) 0) (cont : ∀ e, ContinuousOn (f e) (Icc 0 1))
    (a : κ) : C(ℝ,R3) := ⟨loop p f a,loop_continuous p f join cont a⟩

def halfInterval (r : Fin 2) : Set ℝ := Icc ((r.val:ℝ)/2) (((r.val:ℝ)+1)/2)

/-- Following each oriented half of the original side-and-gap parametrization
suffices, including a circuit consisting of just one side and its gap. -/
theorem circuit_arc_chains {R : R3 → R3 → Prop} (join : ∀ e, f e 1 = f (p e) 0)
    (cont : ∀ e, ContinuousOn (f e) (Icc 0 1))
    (parts : ∀ e (r : Fin 2), ArcChain R (f e ((r.val:ℝ)/2)) (f e (((r.val:ℝ)+1)/2))
      (f e '' halfInterval r)) (a : κ) (j : ℤ) :
    let u := circuitCurve p f join cont a
    let n := 2 * length p a
    ArcChain R (u ((j:ℝ)/n)) (u (((j:ℝ)+1)/n)) (range (unitArc u n j)) := by
  let u := circuitCurve p f join cont a
  let n := 2 * length p a
  have pos : (0:ℝ) < length p a := Nat.cast_pos.mpr (length_pos p a)
  obtain ⟨k,r,eq⟩ : ∃ (k : ℤ) (r : Fin 2), j = 2*k+(r.val:ℤ) := by
    rcases (show j = 2*(j/2) ∨ j = 2*(j/2)+1 by omega) with e|e
    · exact ⟨j/2,0,by simpa using e⟩
    · exact ⟨j/2,1,by simpa using e⟩
  let e := (p^k) a
  have edge (s : I) : unitArc u n j s = f e (((r.val:ℝ)+s)/2) := by
    change walk p f a ((((j:ℝ)+s)/↑(2*length p a))*length p a) = _
    rw [eq,show (((((2*k+(r.val:ℤ)):ℤ):ℝ)+s)/↑(2*length p a))*length p a =
        ((r.val:ℝ)+s)/2+k by push_cast; field_simp; ring]
    apply walk_edge p f join a k
    have low : (0:ℝ) ≤ r.val := by positivity
    have high : (r.val:ℝ) ≤ 1 := by exact_mod_cast (show r.val ≤ 1 from Nat.le_of_lt_succ r.isLt)
    exact ⟨by linarith [s.property.1],by linarith [s.property.2]⟩
  have carrier : range (unitArc u n j) = f e '' halfInterval r := by
    ext x
    constructor
    · rintro ⟨s,rfl⟩
      exact ⟨_,⟨by linarith [s.property.1],by linarith [s.property.2]⟩,(edge s).symm⟩
    · rintro ⟨t,⟨lo,hi⟩,rfl⟩
      let s : I := ⟨2*t-r.val,by constructor <;> linarith⟩
      exact ⟨s,(edge s).trans (congrArg _ (show ((r.val:ℝ)+(2*t-r.val))/2 = t by ring))⟩
  have h0 := (unitArc u n j).source.symm.trans (edge 0)
  have h1 := (unitArc u n j).target.symm.trans (edge 1)
  change ArcChain R (u ((j:ℝ)/n)) (u (((j:ℝ)+1)/n)) (range (unitArc u n j))
  change u ((j:ℝ)/n) = f e (((r.val:ℝ)+0)/2) at h0
  rw [add_zero] at h0
  change u (((j:ℝ)+1)/n) = f e (((r.val:ℝ)+1)/2) at h1
  rw [carrier,h0,h1]
  exact parts e r

/-- The actual finite permutation circuits, indexed once per orbit, with
their orientation and the entire original carrier preserved. -/
theorem permutation_clocked_link {R : R3 → R3 → Prop} (H : TopAmbientIsotopy)
    (edges : ∀ x y, R x y → EdgeClock H x y)
    (join : ∀ e, f e 1 = f (p e) 0) (cont : ∀ e, ContinuousOn (f e) (Icc 0 1))
    (unique : ∀ {a b t u}, t ∈ Ico (0:ℝ) 1 → u ∈ Ico (0:ℝ) 1 → f a t = f b u → a = b ∧ t = u)
    (parts : ∀ e (r : Fin 2), ArcChain R (f e ((r.val:ℝ)/2)) (f e (((r.val:ℝ)+1)/2))
      (f e '' halfInterval r)) :
    ∃ L : ClockedLink (CircuitIndex p), (∀ i t, L.curve i t = H.H 1 (loop p f i.out t)) ∧
      (⋃ i, range (L.curve i)) = H.H 1 '' (⋃ e, f e '' Icc 0 1) ∧
      LinkIsotopic (loop p f) (fun i => ⇑(L.curve i)) := by
  let v (i : CircuitIndex p) := circuitCurve p f join cont i.out
  let u (i : CircuitIndex p) : C(ℝ,R3) :=
    ⟨H.H 1 ∘ v i,(H.continuous.uncurry_left 1).comp (v i).continuous⟩
  have clock (i : CircuitIndex p) := clock_of_arc_chains H edges (v i) (loop_periodic p f i.out)
    (loop_injOn p f unique i.out) (show 2 ≤ 2*length p i.out by have := length_pos p i.out; omega)
    (circuit_arc_chains p f join cont parts i.out)
  have unique' (i j : CircuitIndex p) (s t : ℝ) (eq : u i s = u j t) :
      i = j ∧ ∃ k : ℤ, s = t + k := by
    have he := LeftInverse.injective (H.inv_left 1) eq
    let S := s*length p i.out
    let T := t*length p j.out
    have ef : f ((p^⌊S⌋) i.out) (Int.fract S) = f ((p^⌊T⌋) j.out) (Int.fract T) := he
    have ee := (unique ⟨Int.fract_nonneg S,Int.fract_lt_one S⟩ ⟨Int.fract_nonneg T,Int.fract_lt_one T⟩ ef).1
    have hi : p.SameCycle i.out ((p^⌊S⌋) i.out) := ⟨_,rfl⟩
    have hj : p.SameCycle j.out ((p^⌊T⌋) j.out) := ⟨_,rfl⟩
    have ij : i = j := i.out_eq.symm.trans ((Quotient.sound (hi.trans (ee ▸ hj.symm))).trans j.out_eq)
    subst j
    exact ⟨rfl,equal_mod_period (loop_periodic p f i.out) (loop_injOn p f unique i.out) he⟩
  let L : ClockedLink (CircuitIndex p) := ⟨u,fun i => (loop_periodic p f i.out).comp _,unique',
    fun i => (clock i).1,fun i => (clock i).2⟩
  refine ⟨L,fun _ _ => rfl,?_,H,?_,fun i => ⟨i.out,OrderIso.refl ℝ,fun _ => rfl,fun _ => rfl⟩⟩
  · have rep (i : CircuitIndex p) : range (L.curve i) = H.H 1 '' range (loop p f i.out) := by
      change range (H.H 1 ∘ loop p f i.out) = _
      exact range_comp _ _
    simp_rw [rep,loop_range p f,walk_range p f join]
    rw [←image_iUnion]
    congr 1
    ext x
    simp only [mem_iUnion]
    constructor
    · rintro ⟨_,a,h⟩
      exact ⟨a.val,h⟩
    · rintro ⟨a,h⟩
      let i : CircuitIndex p := ⟦a⟧
      have same : p.SameCycle i.out a := Quotient.exact i.out_eq
      exact ⟨i,⟨a,same⟩,h⟩
  · intro a
    let i : CircuitIndex p := ⟦a⟧
    have same : p.SameCycle i.out a := Quotient.exact i.out_eq
    obtain ⟨c,clock⟩ := circuit_translate p f same
    exact ⟨i,OrderIso.addRight c,fun t => by change t+1+c = t+c+1; ring,
      fun t => congrArg (H.H 1) (clock t)⟩

end
end Submission.Obl.Piccirillo__rankOneOfSliceBraid.BraidingEdge
