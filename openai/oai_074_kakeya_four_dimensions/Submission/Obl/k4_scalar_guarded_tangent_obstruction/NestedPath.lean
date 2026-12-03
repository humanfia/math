import Submission.Obl.k4_scalar_guarded_tangent_obstruction.Accessors

namespace Submission.Obl.k4_scalar_guarded_tangent_obstruction

open MeasureTheory

/-- Finite nested true systems in the original coordinates. Earlier C's
are full layer witnesses; the final selected path uses the last layer.
The full trajectory assignments are retained at every layer. -/
structure NestedPath (p : RawData) (k m B : ℕ)
    (depth horizon : Fin (m + 1) → ℝ) (ε : ℝ) where
  T : Fin (m + 1) → ℕ
  n : Fin (m + 1) → ℕ
  world : (a : Fin (m + 1)) → Fin (n a) → Fin (p.1 k)
  block : (a : Fin (m + 1)) → Fin (n a) → Fin (2 ^ T a)
  assignment : (a : Fin (m + 1)) → Fin (n a) → Set Coeff
  witness : (a : Fin (m + 1)) → Fin (n a) → Set Incidence
  u : (a : Fin (m + 1)) → Fin (n a) → ℝ
  v : (a : Fin (m + 1)) → Fin (n a) → ℝ
  J : (a : Fin (m + 1)) → Fin (n a) → ℝ
  graph : (a : Fin (m + 1)) → Fin (n a) → MvPolynomial (Fin 2) ℝ
  localLists : (a : Fin (m + 1)) → Fin (p.1 k) →
    ((Fin 2 → ℝ) × ℤ) → Finset (Fin (n a))
  terminalLists : (a : Fin (m + 1)) → Fin (p.1 k) →
    ((Fin 2 → ℝ) × ℤ) → Finset (Fin (n a))
  true_system : ∀ a, ChartData p B (depth a) (depth a) (horizon a + ε) ε true k
    (T a) (n a) (world a) (block a) (assignment a) (witness a)
    (u a) (v a) (J a) (graph a) (localLists a)
  terminal_system : ∀ a, ChartData p B (depth a) p.L (horizon a + ε) ε true k
    (T a) (n a) (world a) (block a) (assignment a) (witness a)
    (u a) (v a) (J a) (graph a) (terminalLists a)
  parent : (a : Fin m) → Fin (n a.succ) → Fin (n a.castSucc)
  world_eq : ∀ a i, world a.castSucc (parent a i) = world a.succ i
  assignment_subset : ∀ a i,
    assignment a.succ i ⊆ assignment a.castSucc (parent a i)
  witness_subset : ∀ a i,
    witness a.succ i ⊆ witness a.castSucc (parent a i)
  time_subset : ∀ a i, I (T a.succ) (block a.succ i) ⊆
    I (T a.castSucc) (block a.castSucc (parent a i))
  frame : (a : Fin (m + 1)) → Fin (n a) → Coeff → Coeff
  frame_measurable : ∀ a i, Measurable (frame a i)
  frame_tag : ∀ a i l, (frame a i l).1 = l.1
  frame_y : ∀ a i l t,
    y (frame a i l)
      ((t - ((block a i : ℕ) : ℝ) / (2 : ℝ) ^ T a) / ((2 : ℝ) ^ T a)⁻¹) =
      (y l t - u a i - t * v a i) / J a i
  frame_x : ∀ a i l t,
    x (frame a i l)
      ((t - ((block a i : ℕ) : ℝ) / (2 : ℝ) ^ T a) / ((2 : ℝ) ^ T a)⁻¹) =
      (x l t - MvPolynomial.eval ![t, y l t] (graph a i)) / p.N k ^ (-depth a)

namespace NestedPath

noncomputable section

variable {p : RawData} {k m B : ℕ} {depth horizon : Fin (m + 1) → ℝ} {ε : ℝ}

def timeLength (F : NestedPath p k m B depth horizon ε) (a : Fin (m + 1)) : ℝ :=
  ((2 : ℝ) ^ F.T a)⁻¹

def startTime (F : NestedPath p k m B depth horizon ε)
    (a : Fin (m + 1)) (i : Fin (F.n a)) : ℝ :=
  ((F.block a i : ℕ) : ℝ) / (2 : ℝ) ^ F.T a

def incidenceFrame (F : NestedPath p k m B depth horizon ε)
    (a : Fin (m + 1)) (i : Fin (F.n a)) (z : Incidence) : Incidence :=
  (F.frame a i z.1, (z.2 - F.startTime a i) / F.timeLength a)

/-- The unchanged assigned prior; this never conditions on later success. -/
def fullPrior (F : NestedPath p k m B depth horizon ε)
    (a : Fin (m + 1)) (i : Fin (F.n a)) : Measure Coeff :=
  (p.prior k (F.world a i) (F.assignment a i))⁻¹ •
    ((p.prior k (F.world a i)).restrict (F.assignment a i)).map (F.frame a i)

/-- The earlier layer's capped incidence witness, in its own normalized
time units. This is independent of any later final-path restriction. -/
def layerLaw (F : NestedPath p k m B depth horizon ε)
    (a : Fin (m + 1)) (i : Fin (F.n a)) : Measure Incidence :=
  (ENNReal.ofReal (F.timeLength a) *
    p.prior k (F.world a i) (F.assignment a i))⁻¹ •
      ((mu p k (F.world a i)).restrict (F.witness a i)).map (F.incidenceFrame a i)

def finalEvent (F : NestedPath p k m B depth horizon ε) (g : Fin (p.1 k)) :
    Set Incidence :=
  {z | ∃ i, F.world (Fin.last m) i = g ∧ z ∈ F.witness (Fin.last m) i}

/-- The original-law final path before the entropy window and masks. -/
def finalLaw (F : NestedPath p k m B depth horizon ε) (g : Fin (p.1 k)) :
    Measure Incidence :=
  (mu p k g).restrict (F.finalEvent g)

end

end NestedPath

end Submission.Obl.k4_scalar_guarded_tangent_obstruction
