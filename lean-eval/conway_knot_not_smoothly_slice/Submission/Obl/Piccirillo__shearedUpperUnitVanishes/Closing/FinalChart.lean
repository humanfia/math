-- Adapted from LOT o145, 8620f1f at 8620f1f10c8b, Submission/Obl/Piccirillo__shearedGridReducedLeeRank/Closing/FinalChart.lean.
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.JointChart
import Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing.PortColors

namespace Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing

open ColorBundle PortColors
open scoped Classical
noncomputable section

/-- Closing the two terminal disks identifies equally indexed ports on the
two sides. A lift is one color assignment on the common frontier. -/
def closeWiring (n : ℕ) (E : Type) : Wiring (Fin n) (Fin n) E where
  Lift _ := Fin n → Bool
  finiteLift _ := inferInstance
  left c := c
  right c := c

abbrev Both {n : ℕ} (a b : Fin n → Fin n) :=
  {c : Fin n → Bool // Fits a c ∧ Fits b c}

/-- A numbering of the closed circles and its effect on every boundary
coloring compatible with the two input matchings. -/
structure ClosedChart {n : ℕ} (a b : Fin n → Fin n) where
  count : ℕ
  colors : Both a b ≃ (Fin count → Bool)

def ClosedChart.seam {n : ℕ} {a b : Fin n → Fin n} (T : ClosedChart a b) (E : Type) :
    SeamChart (closeWiring n E) a b where
  count := T.count
  mate := id
  colors φ := T.colors.trans (Equiv.subtypeUnivEquiv (fun _ => fun i => (rfl : φ (id i) = φ i))).symm

private def relation {n : ℕ} (a b : Fin n → Fin n) (i j : Fin n) : Prop := a i = j ∨ b i = j

private def viaQuotient {n : ℕ} (a b : Fin n → Fin n) : Both a b ≃ (Quot (relation a b) → Bool) where
  toFun c := Quot.lift c.val (by
    rintro i j (h | h)
    · exact (c.property.1 i).symm.trans (congrArg c.val h)
    · exact (c.property.2 i).symm.trans (congrArg c.val h))
  invFun f := ⟨fun i => f (Quot.mk _ i),fun i => congrArg f ((Quot.sound (r := relation a b) (Or.inl rfl)).symm),
    fun i => congrArg f ((Quot.sound (r := relation a b) (Or.inr rfl)).symm)⟩
  left_inv _ := rfl
  right_inv f := by funext q; induction q using Quot.ind with | _ => rfl

private def defaultChart {n : ℕ} (a b : Fin n → Fin n) : ClosedChart a b :=
  let Q := Quot (relation a b)
  letI : Fintype Q := Fintype.ofFinite Q
  ⟨Fintype.card Q,(viaQuotient a b).trans ((Fintype.equivFin Q).arrowCongr (Equiv.refl Bool))⟩

def pack {n : ℕ} (f : Fin n → Fin n) : ℕ :=
  (List.finRange n).foldr (fun i acc => (f i).val + 16*acc) 0

def bothEdges (n a b : ℕ) : Both (partner (n := n) a) (partner b) ≃ Boundary (edges n [a,b]) :=
  Equiv.subtypeEquivRight (fun c => by rw [edge_iff]; simp [Fits])

def maskChart (n a b : ℕ) (h : Specification (edges n [a,b]) (circles n [a,b]) id) :
    ClosedChart (partner (n := n) a) (partner b) :=
  ⟨(circles n [a,b]).length,(bothEdges n a b).trans h.chart⟩

private def admissible {n : ℕ} (a b : Fin n → Fin n) : Prop :=
  a = partner (pack a) ∧ b = partner (pack b) ∧
  Specification (edges n [pack a,pack b]) (circles n [pack a,pack b]) id

/-- All functions on a finite frontier have a chart. On recorded packed
matchings use exactly the circle order computed by the disk reader. -/
def finalChart {n : ℕ} (a b : Fin n → Fin n) : ClosedChart a b :=
  if h : admissible a b then
    h.1 ▸ h.2.1 ▸ maskChart n (pack a) (pack b) h.2.2
  else defaultChart a b

def finalCharts (n : ℕ) (E : Type) : Charts (closeWiring n E) :=
  fun a b => (finalChart a b).seam E

theorem finalChart_on (n a b : ℕ) (ha : pack (partner (n := n) a) = a)
    (hb : pack (partner (n := n) b) = b)
    (h : Specification (edges n [a,b]) (circles n [a,b]) id) :
    finalChart (partner (n := n) a) (partner b) = maskChart n a b h := by
  have H : admissible (partner (n := n) a) (partner b) := by
    simpa [admissible,ha,hb] using h
  unfold finalChart
  rw [dite_eq_left H]
  have transport (x y : ℕ) (ea : partner (n := n) a = partner x)
      (eb : partner (n := n) b = partner y) (hs : Specification (edges n [x,y]) (circles n [x,y]) id)
      (ex : x = a) (ey : y = b) : (ea ▸ eb ▸ maskChart n x y hs : ClosedChart (partner a) (partner b)) =
        maskChart n a b h := by
    subst x y
    rfl
  exact transport _ _ H.1 H.2.1 H.2.2 ha hb

end
end Submission.Obl.Piccirillo__shearedUpperUnitVanishes.Closing
