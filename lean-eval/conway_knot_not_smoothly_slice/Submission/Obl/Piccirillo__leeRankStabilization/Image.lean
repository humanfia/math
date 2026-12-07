import Submission.Obl.Piccirillo__leeRankStabilization.Characters

namespace Submission.Obl.Piccirillo__leeRankStabilization
open Submission.Lib.RibbonPresentation Submission.Lib.LeeMovieRank
open Submission.Lib.LeeSaddles (countTrue)
open scoped Classical
noncomputable section

def shade (u : Bool) (t : ℤ) := if u then -t else t

structure Cube (I : Type) where
  hom : I → ℤ
  quant : I → ℤ
  D : I → I → ℚ
  R : Bool → I → ℚ

namespace Cube
variable {I J : Type}
def pull (Y : Cube J) (e : I ≃ J) : Cube I :=
  ⟨fun a => Y.hom (e a),fun a => Y.quant (e a),fun a z => Y.D (e a) (e z),fun o a => Y.R o (e a)⟩

def Supported (X : Cube I) (u : Bool) (k : ℤ) (x : I → ℚ) :=
  ∀ a, x a ≠ 0 → X.hom a = 0 ∧ k ≤ shade u (X.quant a)

def diff [Fintype I] (X : Cube I) (u : Bool) (x : I → ℚ) (z : I) :=
  ∑ a, coeffAt X.D u z a * x a

def readout [Fintype I] (X : Cube I) (x : I → ℚ) (o : Bool) := ∑ a, X.R o a * x a

def Realizes [Fintype I] (X : Cube I) (u : Bool) (k : ℤ) (y : Bool → ℚ) :=
  ∃ x, X.Supported u k x ∧ (∀ z, X.diff u x z = 0) ∧ X.readout x = y

theorem realizes_pull [Fintype I] [Fintype J] (Y : Cube J) (e : I ≃ J)
    (u : Bool) (k : ℤ) (y : Bool → ℚ) : (Y.pull e).Realizes u k y ↔ Y.Realizes u k y := by
  have transport {I J : Type} [Fintype I] [Fintype J] (Y : Cube J) (e : I ≃ J) :
      Y.Realizes u k y → (Y.pull e).Realizes u k y := by
    rintro ⟨x,hs,hd,hr⟩
    refine ⟨x ∘ e,fun i => hs (e i),fun i => ?_,funext fun o => ?_⟩
    · exact (e.sum_comp (fun a => coeffAt Y.D u (e i) a * x a)).trans (hd (e i))
    · exact (e.sum_comp (fun a => Y.R o a * x a)).trans (congrFun hr o)
  refine ⟨fun h => ?_,transport Y e⟩
  have hi := transport (Y.pull e) e.symm h
  simpa only [pull,Equiv.apply_symm_apply] using hi
end Cube

def cutData (d : Diagram) : Cube (State d) := ⟨deg,q,entry,row⟩
def fullData (d : Diagram) (h : 0 < d.word.length) : Cube (Enhancement d) :=
  ⟨homDegree,quantumDegree,coefficient,Curl.fullRow h⟩

def filteredSpace {I : Type} [Fintype I] (q : I → ℤ) (A : Matrix Bool I ℚ)
    (Z : Submodule ℚ (I → ℚ)) (u : Bool) (k : ℤ) :=
  (Z ⊓ (LinearMap.funLeft ℚ ℚ (Subtype.val : {i // shade u (q i) < k} → I)).ker).map A.mulVecLin

theorem mem_filteredSpace {I : Type} [Fintype I] (q : I → ℤ) (A : Matrix Bool I ℚ)
    (Z : Submodule ℚ (I → ℚ)) (u : Bool) (k : ℤ) (y : Bool → ℚ) :
    y ∈ filteredSpace q A Z u k ↔
    ∃ x ∈ Z, (∀ i, x i ≠ 0 → k ≤ shade u (q i)) ∧ (∀ o, ∑ i, A o i * x i = y o) := by
  constructor
  · rintro ⟨x,⟨hz,hl⟩,rfl⟩
    refine ⟨x,hz,fun i hi => le_of_not_gt fun h => hi (congrFun hl ⟨i,h⟩),fun _ => rfl⟩
  · rintro ⟨x,hz,hl,hy⟩
    refine ⟨x,⟨hz,funext fun i => ?_⟩,funext hy⟩
    exact not_ne_iff.mp (fun h => i.property.not_ge (hl i h))

local instance (d : Diagram) (i : ℤ) : Fintype (Basis d i) := Fintype.ofFinite _
local instance (d : Diagram) : Fintype (Enhancement d) := Fintype.ofFinite _

def emptyQ (n : ℕ) (l : Fin n → Bool) : ℤ := (n : ℤ) - 2 * (countTrue l : ℤ)

def reached (d : Diagram) (u : Bool) (k : ℤ) : Submodule ℚ (Bool → ℚ) :=
  if h : 0 < d.word.length then
    filteredSpace (fun a : Basis d 0 => quantumDegree a.val) (orientationRows d h) (cycles d u) u k
  else
    filteredSpace (emptyQ d.strands) (fun o l => character o l) ⊤ u k

theorem rank_reached (d : Diagram) (u : Bool) (k : ℤ) : rank d u k = Module.finrank ℚ (reached d u k) := by
  by_cases h : 0 < d.word.length
  · rw [reached,dite_eq_left h,rank,dite_eq_left h]; rfl
  · rw [reached,dite_eq_right h,rank,dite_eq_right h]; rfl

theorem edge_degree {d : Diagram} {a z : Enhancement d} (h : coefficient a z ≠ 0) :
    homDegree z = homDegree a + 1 := by
  by_contra hn
  apply h
  apply Finset.sum_eq_zero
  intro j _
  apply ite_eq_right
  rintro ⟨he,_⟩
  have ht : z.1 = toggle j a.1 := by
    funext i
    by_cases hi : i = j
    · simp [toggle,hi,he.1,he.2.1]
    · simp [toggle,hi,he.2.2 i hi]
  have hc := toggle_count j a.1
  rw [← ht,he.1] at hc
  simp only [Bool.toNat_false,Bool.not_false,Bool.toNat_true,Nat.add_zero] at hc
  change ones z.1 = ones a.1 + 1 at hc
  exact hn (by delta homDegree; rw [hc]; push_cast; ring)

private theorem cycle_basis {d : Diagram} (u : Bool) (v : Chain d 0) :
    v ∈ cycles d u ↔ ∀ z : Basis d (if u then -1 else 1),
      ∑ a : Basis d 0, coeffAt coefficient u z.val a.val * v a = 0 := by
  cases u <;> exact funext_iff

private theorem sum_basis {d : Diagram} (x : Enhancement d → ℚ) (hx : ∀ a, x a ≠ 0 → homDegree a = 0)
    (f : Enhancement d → ℚ) : ∑ a, f a * x a = ∑ a : Basis d 0, f a.val * x a.val := by
  rw [← Fintype.sum_subtype_add_sum_subtype (fun a : Enhancement d => homDegree a = 0)]
  have hn (a : {z : Enhancement d // ¬homDegree z = 0}) : x a.val = 0 :=
    not_ne_iff.mp (fun h => a.property (hx _ h))
  simp only [hn,mul_zero,Finset.sum_const_zero,add_zero]
  congr 3
  exact Subsingleton.elim _ _

theorem mem_nonempty {d : Diagram} (h : 0 < d.word.length) (u : Bool) (k : ℤ) (y : Bool → ℚ) :
    y ∈ reached d u k ↔ (fullData d h).Realizes u k y := by
  rw [reached,dite_eq_left h,mem_filteredSpace]
  constructor
  · rintro ⟨v,hv,hs,hy⟩
    let x (a : Enhancement d) := if ha : homDegree a = 0 then v ⟨a,ha⟩ else 0
    have hx (a : Enhancement d) (ha : x a ≠ 0) : homDegree a = 0 := by
      by_contra hh; exact ha (dite_eq_right hh)
    have xv (a : Basis d 0) : x a.val = v a := dite_eq_left a.property
    refine ⟨x,fun a ha => ⟨hx a ha,hs ⟨a,hx a ha⟩ (by rwa [← xv])⟩,fun z => ?_,funext fun o => ?_⟩
    · change ∑ a, coeffAt coefficient u z a * x a = 0
      rw [sum_basis x hx]
      simp only [xv]
      by_cases hz : homDegree z = (if u then -1 else 1)
      · exact (cycle_basis u v).mp hv ⟨z,hz⟩
      · apply Finset.sum_eq_zero
        intro a _
        suffices hh : coeffAt coefficient u z a.val = 0 by rw [hh,zero_mul]
        by_contra hn
        have hg := a.property
        cases u
        · have := edge_degree (show coefficient a.val z ≠ 0 from hn); exact hz (by simp; omega)
        · have := edge_degree (show coefficient z a.val ≠ 0 from hn); exact hz (by simp; omega)
    · change ∑ a, Curl.fullRow h o a * x a = y o
      rw [sum_basis x hx]
      simp only [xv]
      exact hy o
  · rintro ⟨x,hs,hd,hy⟩
    have hx (a : Enhancement d) (ha : x a ≠ 0) : homDegree a = 0 := (hs a ha).1
    refine ⟨fun i => x i.val,(cycle_basis u _).mpr (fun z => ?_),fun i hi => (hs _ hi).2,fun o => ?_⟩
    · exact (sum_basis x hx _).symm.trans (hd z.val)
    · exact (sum_basis x hx (Curl.fullRow h o)).symm.trans (congrFun hy o)

end
end Submission.Obl.Piccirillo__leeRankStabilization
