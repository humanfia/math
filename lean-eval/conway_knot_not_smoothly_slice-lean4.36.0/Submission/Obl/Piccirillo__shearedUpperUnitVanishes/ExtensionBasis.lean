-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/ExtensionBasis.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.StageSelectors
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.RawWord

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionBasis

open ColorBundle DiskReplay DiskReplay.DiskValue

abbrev ID (t : DiskReplay.Table) := {i : Fin t.size // t.live i.val = true}

noncomputable def vertexBundle (t : DiskReplay.Table) (n : ℕ) : ColorBundle (Fin n) :=
  SemanticDisk.generators { ReplaySemanticDisk.table t 0 with width := n }

abbrev ports (c : Crossing) (t : DiskReplay.Table) (a : ID t) (b : Bool) :=
  (c.geometry t).ports ⟨(t.vertex a.val.val).matching,b⟩

abbrev Children (c : Crossing) (t : DiskReplay.Table) :=
  (p : ID t × Bool) × Fin (2^(ports c t p.1 p.2).2)

variable {c : Crossing} {t u : DiskReplay.Table} {fromId : ℕ → Child} {idOf : Child → ℕ}
variable {rows : Ops} (E : Extension c t u fromId idOf rows)

def record (z : Children c t) : Child := ⟨z.1.1.val.val,z.1.2,z.2.val⟩

theorem record_mem (z : Children c t) : record z ∈ (c.geometry t).childrenOf t z.1.1.val.val := by
  simp only [Ops.childrenOf,z.1.1.property,ite_true,List.mem_flatMap,List.mem_map,List.mem_range]
  refine ⟨z.1.2,?_,z.2.val,z.2.isLt,rfl⟩
  cases z.1.2 <;> simp

def childAt (i : ID u) : Children c t := by
  let z := fromId i.val.val
  have h := E.noExtra i.val.val i.val.isLt
  change (c.geometry t).admissible t z = true at h
  simp only [Ops.admissible,Bool.and_eq_true,decide_eq_true_eq] at h
  exact ⟨(⟨⟨z.parent,h.1.1⟩,h.1.2⟩,z.bit),⟨z.label,h.2⟩⟩

theorem record_childAt (i : ID u) : record (childAt E i) = fromId i.val.val := rfl

def idAt (z : Children c t) : ID u :=
  let inRange := (E.inRange _ z.1.1.val.isLt _ (record_mem z)).1
  ⟨⟨idOf (record z),inRange⟩,E.live _ inRange⟩

theorem record_injective : Function.Injective (@record c t) := by
  rintro ⟨⟨⟨⟨i,hi⟩,li⟩,b⟩,⟨x,hx⟩⟩ ⟨⟨⟨⟨j,hj⟩,lj⟩,d⟩,⟨y,hy⟩⟩ h
  obtain ⟨rfl,rfl,rfl⟩ := Child.mk.inj h
  rfl

def children : ID u ≃ Children c t where
  toFun := childAt E
  invFun := idAt E
  left_inv i := Subtype.ext (Fin.ext (E.inverseOnChildren i.val.val i.val.isLt))
  right_inv z := record_injective (E.inRange _ z.1.1.val.isLt _ (record_mem z)).2

noncomputable section
open scoped Classical

abbrev leaf (neg : Bool) := (RawWord.crossing neg).shape.bundle

def oneLeaf (neg : Bool) : Bool ≃ (leaf neg).Gen where
  toFun b := ⟨b,Empty.elim⟩
  invFun x := x.1
  left_inv _ := rfl
  right_inv := fun ⟨b,_l⟩ => congrArg (Sigma.mk b) (Subsingleton.elim (α := Empty → Bool) _ _)

variable {n m : ℕ} {G : Wiring (Fin n) (Fin 4) (Fin m)} (F : Charts G)

abbrev cell (a : ID t) (b : Bool) :=
  F ((vertexBundle t n).mate a) ((leaf c.negative).mate (oneLeaf c.negative b))

structure PortsLaw (c : Crossing) (t : DiskReplay.Table) : Prop where
  count : ∀ a b, (cell (c := c) (t := t) F a b).count = (ports c t a b).2
  mate : ∀ a b, (cell (c := c) (t := t) F a b).mate = SemanticDisk.packedMate (ports c t a b).1

variable (P : PortsLaw F c t)

def wordLabels {s k : ℕ} (h : s = k) : Fin (2^k) ≃ (Fin s → Bool) :=
  (finCongr (congrArg (fun n : ℕ => 2^n) h.symm)).trans (labelEquiv s)

def joinedChildren : Children c t ≃ (F.joined (vertexBundle t n) (leaf c.negative)).Gen :=
  Equiv.sigmaCongr (Equiv.prodCongr (Equiv.refl (ID t)) (oneLeaf c.negative)) fun p =>
    wordLabels (P.count p.1 p.2)

def index : ID u ≃ (F.joined (vertexBundle t n) (leaf c.negative)).Gen := (children E).trans (joinedChildren F P)

theorem digit_degree {s k : ℕ} (h : s = k) (v : Fin (2^k)) :
    Charts.loopDegree (wordLabels h v) = (k : ℤ) - 2*((List.range k).countP v.val.testBit : ℤ) := by
  subst s
  change (k : ℤ) - 2*(Nat.card {i : Fin k // v.val.testBit i.val = true} : ℤ) = _
  have hr : List.ofFn (fun i : Fin k => i.val) = List.range k := by
    apply List.ext_getElem (by simp)
    intro j h₁ h₂
    simp
  rw [← hr,List.countP_ofFn,Nat.card_eq_fintype_card,Fintype.card_subtype]

theorem graded (i : ID u) : u.vertex i.val.val = (c.geometry t).atVertex c t (record (children E i)) :=
  E.graded _ i.val.isLt

def renumber : Renumber (vertexBundle u m) (F.joined (vertexBundle t n) (leaf c.negative)) where
  index := index E F P
  mate i := by
    let z := children E i
    change (cell F z.1.1 z.1.2).mate = SemanticDisk.packedMate (u.vertex i.val.val).matching
    rw [graded E i]
    exact P.mate _ _
  hom i := by
    let z := children E i
    change (t.vertex z.1.1.val.val).hom + ((z.1.2.toNat : ℤ) - c.negative.toNat) = (u.vertex i.val.val).hom
    rw [graded E i]
    change _ = (t.vertex z.1.1.val.val).hom + z.1.2.toNat - c.negative.toNat
    omega
  grade i := by
    let z := children E i
    change (t.vertex z.1.1.val.val).quantum + (((z.1.2.toNat : ℤ) + (if c.negative then -2 else 1)) +
      Pattern.labelDegree (fun e : Empty => Empty.elim e)) +
      Charts.loopDegree (wordLabels (P.count z.1.1 z.1.2) z.2) = (u.vertex i.val.val).quantum
    rw [graded E i,digit_degree]
    change _ = (t.vertex z.1.1.val.val).quantum + z.1.2.toNat + (if c.negative then -2 else 1) +
      ((ports c t z.1.1 z.1.2).2 : ℤ) - 2*((List.range (ports c t z.1.1 z.1.2).2).countP z.2.val.testBit : ℤ)
    rw [show Pattern.labelDegree (fun e : Empty => Empty.elim e) = 0 by simp [Pattern.labelDegree]]
    ring

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.ExtensionBasis
