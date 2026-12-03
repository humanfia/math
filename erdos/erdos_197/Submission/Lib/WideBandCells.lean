-- Adapted from: here:o008
import Submission.Lib.RankedDilation

/-!
Finite residue cells and divided integer windows for the wide-band argument of
section 4. The interval counts and marked changes use the conventions of the
o008 finite interval and anchor-sum lemmas.
-/

namespace Submission.Lib.WideBandCells

open Filter MeasureTheory Set
open Submission.Lib.RankedDilation
open scoped Pointwise

noncomputable section

def colour (e : Bool → ℕ → ℕ) (n : ℤ) : Bool := by
  classical exact decide (n.toNat ∈ range (e true))

def intervalCount (S : Set ℤ) (lo hi : ℤ) : ℤ := by
  classical exact ↑((Finset.Ico lo hi).filter (· ∈ S)).card

def fraction (lo hi : ℤ) (S : Set ℤ) : ℝ :=
  (intervalCount S lo hi : ℝ) / ((hi - lo : ℤ) : ℝ)

def cut (x T : ℝ) : ℤ := ⌈x * T⌉

def LowerProportions (e : Bool → ℕ → ℕ) (L U d : ℝ) : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (v : ℤ) (c : Bool), ∀ᶠ T : ℝ in atTop,
    d ≤ fraction (cut L T) (cut U T) {i | colour e (M * i + v) = c}

def anchors (e : Bool → ℕ → ℕ) (M : ℕ) (v : ℤ) (c : Bool) : Set ℕ :=
  {i | 0 < i ∧ 0 < (M : ℤ) * i + v ∧ colour e ((M : ℤ) * i + v) = c}

def anchorCount (B : Set ℕ) (a b : ℕ) : ℕ := by
  classical exact ((Finset.Ioc a b).filter (· ∈ B)).card

def AnchorDensity (e : Bool → ℕ → ℕ) (d : ℝ) : Prop :=
  ∀ (M : ℕ), 0 < M → ∀ (v : ℤ) (c : Bool), let B := anchors e M v c
    (∀ᶠ n : ℕ in atTop, d * n ≤ anchorCount B 0 n) ∧ ∃ p, p ∈ B ∧ p + 1 ∈ B

/-- A common order for all additive bases of positive divided anchor indices. -/
def UniformAnchorOrder (e : Bool → ℕ → ℕ) : Prop :=
  ∃ h : ℕ, 0 < h ∧ ∀ (M : ℕ), 0 < M → ∀ (v : ℤ) (c : Bool),
    ∀ᶠ n : ℕ in atTop, n ∈ h • anchors e M v c

local instance (P : Law) (c : Bool) (I : Set ℝ) : IsFiniteMeasure (bandRanks P c I) :=
  ((P : Measure Entry).restrict _).isFiniteMeasure_map _

/-- On A each colour has a measurable rank graph with an atomless rank field. -/
def HasRankGraphs (m : Model) (I : Set ℝ) (A : Set Phase) : Prop :=
  ∀ c : Bool, let joint := bandRanks (projectLaw m.ordinaryCoordinate m.law) c I
    ∃ R : Phase → ℝ, Measurable R ∧
      (∀ p ∈ A, ∀ᵐ v ∂joint.condKernel p, v = R p) ∧
      ∀ v : ℝ, Measure.map R (m.ordinaryHaar.restrict A) {v} = 0

/-- The increasing sign for every atomless rank on a measurable phase set.
Applying this property to the negative rank gives the other sign. -/
def HasReferencePairs (m : Model) : Prop :=
  let μ : Measure m.group := m.haar.comap Subtype.val
  ∀ (T : Set m.group), MeasurableSet T → ∀ R : m.group → ℝ, Measurable R →
    (∀ v, μ (T ∩ R ⁻¹' {v}) = 0) →
    ∀ᵐ s ∂μ, s ∈ T → 0 < μ {l | l ∈ T ∧ reflect s l ∈ T ∧ R l < R (reflect s l)}

inductive Site
  | base | upper | lower
  deriving DecidableEq

def middle (opposed c : Bool) : Site := if opposed && c then .lower else .upper

/-- The agreeing orders give one outward edge in both colours. The opposite
orders give two paths back to the base, with reversed colour tests. -/
inductive Edge (opposed : Bool) : Site → Site → Bool → Prop
  | out (c : Bool) : Edge opposed .base (middle opposed c) c
  | back (h : opposed = true) (c : Bool) : Edge opposed (middle opposed c) .base (!c)

def Before (S T : Set ℝ) : Prop := ∀ x ∈ S, ∀ y ∈ T, x < y

structure Cells where
  modulus : ℕ
  positive : 0 < modulus
  opposed : Bool
  residues : Site → Set (ZMod modulus)
  centre : Site → ℤ
  centre_mem : ∀ t, (centre t : ZMod modulus) ∈ residues t
  window : ZMod modulus → Bool → Set ℝ
  window_open : ∀ z c, IsOpen (window z c)
  ordered : ∀ t u c, Edge opposed t u c → ∀ z ∈ residues t, ∀ w ∈ residues u,
    Before (window z c) (window w c)
  references : ∀ t u c, Edge opposed t u c →
    (∃ l ∈ residues t, let f := 2*l - (centre t : ZMod modulus)
      f ∈ residues t ∧ Before (window f c) (window l c)) ∧
    (∃ l ∈ residues u, let f := 2*l - (centre u : ZMod modulus)
      f ∈ residues u ∧ Before (window l c) (window f c))

/-- Each cell has band mass of missed rank windows at most θ/M. -/
def Cells.BandError (D : Cells) (m : Model) (a b θ : ℝ) : Prop :=
  ∀ z : ZMod D.modulus, (m.law : Measure Entry)
    {u | u.1.1 ∈ Ioo a b ∧ u.1.2 (m.ordinaryCoordinate (D.modulus - 1)) =
      (((z.val : ℝ) / D.modulus : ℝ) : AddCircle (1 : ℝ)) ∧ u.2.2 ∉ D.window z u.2.1} ≤
      ENNReal.ofReal (θ / D.modulus)

def Cells.form (D : Cells) (s v i : ℤ) : ℤ := s * D.modulus * i + v

def Cells.word (D : Cells) (e : Bool → ℕ → ℕ) (i : ℤ) : Bool :=
  colour e (D.form 1 (D.centre .base) i)

def Cells.RankErrors (D : Cells) (e : Bool → ℕ → ℕ) (N : ℕ → ℝ) (L U η : ℝ) : Prop :=
  ∀ s : ℤ, s = 1 ∨ s = 2 ∨ s = 4 → ∀ v : ℤ, ∀ᶠ j in atTop,
    let T := N j / D.modulus
    fraction (cut L T) (cut U T) {i | let n := D.form s v i
      let c := colour e n
      rankAt (e c) (N j) (Function.invFun (e c) n.toNat) ∉ D.window (v : ZMod D.modulus) c} ≤ η

def Cells.AtLevel (D : Cells) (s : ℤ) (t : Site) : Prop :=
  (s = 1 ∧ t = .base) ∨ (s = 2 ∧ ∃ c, t = middle D.opposed c) ∨
    (s = 4 ∧ D.opposed = true ∧ t = .base)

/-- Along any fixed form of a designated type the colour follows the base
word, complemented at slope two, up to an η fraction of divided inputs. -/
def Cells.ColourErrors (D : Cells) (e : Bool → ℕ → ℕ) (N : ℕ → ℝ) (L U η : ℝ) : Prop :=
  ∀ (s v : ℤ) (t : Site), D.AtLevel s t → (v : ZMod D.modulus) ∈ D.residues t →
    ∀ᶠ j in atTop, let T := N j / D.modulus
      fraction (cut L T) (cut U T) {i | colour e (D.form s v i) ≠
        (if s = 2 then !(D.word e i) else D.word e i)} ≤ η

def HasRefPair (word : ℤ → Bool) (E : Set ℤ) (lo hi i : ℤ) (c : Bool) : Prop :=
  ∃ l : ℤ, l ∈ Ico lo hi ∧ 2*l-i ∈ Ico lo hi ∧ l ∉ E ∧ 2*l-i ∉ E ∧
    word l = c ∧ word (2*l-i) = c

def MarkedChanges (word : ℤ → Bool) (E : Set ℤ) (lo hi : ℤ) : Prop :=
  ∀ i, lo ≤ i → i+1 < hi → word i ≠ word (i+1) →
    i ∈ E ∧ i+1 ∈ E ∧ ¬ (HasRefPair word E lo hi i false ∧ HasRefPair word E lo hi i true)

def Cells.SparseMarks (D : Cells) (e : Bool → ℕ → ℕ) (N : ℕ → ℝ) (L U τ : ℝ) : Prop :=
  ∀ᶠ j in atTop, let T := N j / D.modulus
    let lo := cut L T
    let hi := cut U T
    lo < hi ∧ ∃ E : Set ℤ, MarkedChanges (D.word e) E lo hi ∧ fraction lo hi E ≤ τ

end
end Submission.Lib.WideBandCells
