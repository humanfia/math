import Submission.Obl.Configuration__existsPoweredPairDirection.FacePairing
import Submission.Obl.Configuration__existsPoweredPairDirection.Prism

open Convexity Topology Set ContinuousMap Function
open scoped unitInterval

namespace Submission.Obl.Configuration__existsPoweredPairDirection

noncomputable section

variable {n : ℕ} {G : Type} [TopologicalSpace G] [Group G] [IsTopologicalGroup G] [PathConnectedSpace G]

def growSimplex (a : C(Delta n,G)) : (1 : C(Delta n,G)).Homotopy a :=
  (((box_null (a.comp (fromCube n))).some.symm).compContinuousMap (toUpper n)).cast rfl
    (by ext p; simp [fromCube_toUpper])

def insertHead {M A : Type*} (x : A) (a : M → A) (j : Option M) := j.elim x a

omit [Group G] [IsTopologicalGroup G] [PathConnectedSpace G] in
theorem insertHead_apply {M X : Type*} [TopologicalSpace X] (x : C(X,G)) (a : M → C(X,G))
    (j : Option M) (z : X) : (insertHead x a j) z = j.elim (x z) (fun i ↦ a i z) := by
  cases j <;> rfl

namespace PrismRule

variable {M : Type*} (A : PrismRule n M G) {a b : M → C(Prism n,G)}

omit [PathConnectedSpace G] in
theorem cap_perm (s : Bool) (e : Equiv.Perm M)
    (h : ∀ j p, a j (tip s,p) = b (e j) (tip s,p)) (p : Delta n) :
    A.op a (tip s,p) = A.op b (tip s,p) :=
  (A.cap s a (b ∘ e) h p).trans (DFunLike.congr_fun (A.permute b e) _)

omit [PathConnectedSpace G] in
theorem side_perm (i : Fin (n+1)) (e : Equiv.Perm M)
    (h : ∀ j (z : Prism n), z.2.weights i = 0 → a j z = b (e j) z)
    (z : Prism n) (hz : z.2.weights i = 0) : A.op a z = A.op b z :=
  (A.side i a (b ∘ e) h z hz).trans (DFunLike.congr_fun (A.permute b e) z)

end PrismRule

/-- Two prisms share their top and remain at the same value along the lateral boundary.
Traversing the second one backwards joins their bottom maps relative to that boundary. -/
def joinPrisms (v w : C(Prism n,G)) (l r : C(Delta n,G))
    (hvl : ∀ p, v (0,p) = l p) (hwr : ∀ p, w (0,p) = r p)
    (ht : ∀ p, v (1,p) = w (1,p))
    (hvs : ∀ t p, p ∈ border n → v (t,p) = l p)
    (hws : ∀ t p, p ∈ border n → w (t,p) = r p) : l.HomotopyRel r (border n) := by
  let m := w.comp ((ContinuousMap.const _ 1).prodMk (ContinuousMap.id (Delta n)))
  let H : l.HomotopyRel m (border n) :=
    ⟨⟨v,hvl,ht⟩,fun t p hp ↦ hvs t p hp⟩
  let K : r.HomotopyRel m (border n) :=
    ⟨⟨w,hwr,fun _ ↦ rfl⟩,fun t p hp ↦ hws t p hp⟩
  exact H.trans K.symm

/-- A formal normalized filling of a based simplex in a connected group gives an actual
homotopy of a positive power, fixed on the simplex boundary. -/
theorem homotopic_power_of_facePairs {f : C(Delta n,G)} {c : G} (F : FacePairs f c)
    (hc : ∀ p ∈ border n, f p = c) :
    ∃ d : ℕ, 0 < d ∧ (f ^ d).HomotopicRel (ContinuousMap.const _ (c ^ d)) (border n) := by
  let m := F.count
  let A : PrismRule n (Option (Fin m)) G := exists_prism_rule.some
  let C := ContinuousMap.const (Prism n) c
  let main (a : Fin m → C(Delta (n+1),G)) :=
    insertHead C (fun i ↦ (a i).comp (simplexCone n))
  let extra (i : Fin m) := growSimplex ((F.b i).comp (faceIn 0))
  let aux (g : C(Delta n,G)) := insertHead (g.comp ContinuousMap.snd)
    (fun i : Fin m ↦ (extra i).toContinuousMap)
  let constC := ContinuousMap.const (Delta n) c
  have aux_one (g : C(Delta n,G)) (p : Delta n) : A.op (aux g) (0,p) = (g p) ^ A.D := by
    let s := insertHead (g.comp (@ContinuousMap.snd I (Delta n) _ _)) (fun _ : Fin m ↦ 1)
    have e := A.cap false (aux g) s (fun j q ↦ by
      cases j with
      | none => rfl
      | some i => exact (extra i).apply_zero q) p
    have hs := A.single s none (fun j hj ↦ by cases j <;> simp_all [s,insertHead])
    exact e.trans ((DFunLike.congr_fun hs (0,p)).trans rfl)
  have mbot (p : Delta n) : A.op (main F.a) (0,p) = A.op (main F.b) (0,p) := by
    obtain ⟨e,he⟩ := F.side 0
    apply A.cap_perm false e.optionCongr _ p
    intro j q
    cases j with
    | none => rfl
    | some j => exact he j _ (by rw [cone_succ]; exact zero_mul _)
  have mside (i : Fin (n+1)) (z : Prism n) (hz : z.2.weights i = 0) :
      A.op (main F.a) z = A.op (main F.b) z := by
    obtain ⟨e,he⟩ := F.side i
    apply A.side_perm i e.optionCongr _ z hz
    intro j z hz
    cases j with
    | none => rfl
    | some j => exact he j _ (by rw [cone_succ,hz,mul_zero])
  have aside (i : Fin (n+1)) (z : Prism n) (hz : z.2.weights i = 0) :
      A.op (aux f) z = A.op (aux constC) z := by
    apply A.side i _ _ _ z hz
    intro j z hz
    cases j with
    | none => exact hc z.2 ⟨i,hz⟩
    | some j => rfl
  have main_top (a : Fin m → C(Delta (n+1),G)) (j : Option (Fin m)) (p : Delta n) :
      main a j (1,p) = j.elim c (fun i ↦ a i (faceIn 0 p)) := by
    rw [show main a j (1,p) = _ from insertHead_apply _ _ _ _]
    simp [C,cone_top]
  have aux_top (g : C(Delta n,G)) (j : Option (Fin m)) (p : Delta n) :
      aux g j (1,p) = j.elim (g p) (fun i ↦ F.b i (faceIn 0 p)) := by
    cases j with
    | none => rfl
    | some j => exact (extra j).apply_one p
  have mtop (p : Delta n) : A.op (main F.a) (1,p) = A.op (aux f) (1,p) := by
    obtain ⟨e,he⟩ := F.top
    exact A.cap_perm true e (fun j q ↦ (main_top _ j q).trans ((he j q).trans (aux_top _ _ q).symm)) p
  have btop (p : Delta n) : A.op (main F.b) (1,p) = A.op (aux constC) (1,p) :=
    A.cap true _ _ (fun j q ↦ (main_top _ j q).trans (aux_top constC j q).symm) p
  let val := ContinuousMap.const (Prism n) (c ^ A.D)
  let v := A.op (aux f) / A.op (aux constC) * val
  let w := A.op (main F.a) / A.op (main F.b) * val
  refine ⟨A.D,A.positive,⟨joinPrisms v w (f ^ A.D) (ContinuousMap.const _ (c ^ A.D))
    ?_ ?_ ?_ ?_ ?_⟩⟩
  · intro p
    simp [v, val, aux_one, constC]
  · intro p
    simp [w, val, mbot]
  · intro p
    simp [v, w, mtop, btop]
  · intro t p hp
    obtain ⟨i,hi⟩ := hp
    simp [v, val, aside i (t,p) hi, hc p ⟨i,hi⟩]
  · intro t p hp
    obtain ⟨i,hi⟩ := hp
    simp [w, val, mside i (t,p) hi]

end
end Submission.Obl.Configuration__existsPoweredPairDirection
