-- Adapted from: here:o031
import Mathlib.Algebra.PresentedMonoid.Basic
import Submission.Lib.BraidBands.BandWords

import Submission.Lib.ArtinMarkov.Components

/-! Artin braid groups and the realization of Markov operations by valid braid-word movies. -/

namespace Submission.Lib.ArtinMarkov

open Submission.Lib.RibbonPresentation Submission.Lib.BraidBands

/-- A signed Artin generator at fixed braid index, numbered from one. -/
abbrev Letter (n : ℕ) := {g : ℤ // 0 < g.natAbs ∧ g.natAbs < n}

def opposite {n : ℕ} (a : Letter n) : Letter n := ⟨-a.val, by simpa using a.property⟩

theorem opposite_opposite {n : ℕ} (a : Letter n) : opposite (opposite a) = a :=
  Subtype.ext (neg_neg _)

abbrev Word (n : ℕ) := FreeMonoid (Letter n)

def spell {n : ℕ} (a : Word n) : List ℤ := a.toList.map Subtype.val

theorem spell_valid {n : ℕ} (a : Word n) : WordValid n (spell a) := by
  rintro g hg
  obtain ⟨l, _, rfl⟩ := List.mem_map.mp hg
  exact l.property

theorem spell_mul {n : ℕ} (a b : Word n) : spell (a * b) = spell a ++ spell b :=
  List.map_append

def readWord {n : ℕ} (w : List ℤ) (hw : WordValid n w) : Word n :=
  .ofList (w.attach.map (fun g => ⟨g.val, hw _ g.property⟩))

theorem spell_readWord {n : ℕ} (w : List ℤ) (hw : WordValid n w) :
    spell (readWord w hw) = w := by simp [spell, readWord, List.map_map, Function.comp_def]

open FreeMonoid (of) in
/-- Relations presenting the braid group on signed generators. -/
inductive ArtinRel (n : ℕ) : Word n → Word n → Prop
  | cancel (a : Letter n) : ArtinRel n (of a * of (opposite a)) 1
  | far (a b : Letter n) (h : a.val.natAbs + 1 < b.val.natAbs) :
      ArtinRel n (of a * of b) (of b * of a)
  | three (a b : Letter n) (ha : 0 < a.val) (hb : b.val = a.val + 1) :
      ArtinRel n (of a * of b * of a) (of b * of a * of b)

abbrev BraidMonoid (n : ℕ) := PresentedMonoid (ArtinRel n)

/-- All signed generators are units, so their words take values in this group. -/
abbrev Braid (n : ℕ) := (BraidMonoid n)ˣ

def crossing {n : ℕ} (a : Letter n) : Braid n where
  val := PresentedMonoid.of _ a
  inv := PresentedMonoid.of _ (opposite a)
  val_inv := PresentedMonoid.mk_eq_mk_of_rel (ArtinRel.cancel a)
  inv_val := by
    have h := PresentedMonoid.mk_eq_mk_of_rel (ArtinRel.cancel (opposite a))
    rw [opposite_opposite] at h
    exact h

def braidValue {n : ℕ} : Word n →* Braid n := FreeMonoid.lift crossing

theorem braidValue_of {n : ℕ} (a : Letter n) : braidValue (FreeMonoid.of a) = crossing a :=
  FreeMonoid.lift_eval_of _ _

theorem crossing_opposite {n : ℕ} (a : Letter n) : crossing (opposite a) = (crossing a)⁻¹ :=
  Units.ext rfl

theorem coe_braidValue {n : ℕ} (a : Word n) :
    (braidValue a : BraidMonoid n) = PresentedMonoid.mk _ a := by
  induction a using FreeMonoid.inductionOn with
  | one => rfl
  | of a => rw [braidValue_of]; rfl
  | mul a b ha hb => simp only [map_mul, Units.val_mul, ha, hb]

theorem braidValue_surjective {n : ℕ} : Function.Surjective (braidValue (n := n)) := by
  intro b
  obtain ⟨a, ha⟩ := PresentedMonoid.surjective_mk (b : BraidMonoid n)
  exact ⟨a, Units.ext ((coe_braidValue a).trans ha)⟩

def asDiagram {n : ℕ} (a : Word n) : Diagram := ⟨n, spell a⟩

theorem asDiagram_valid {n : ℕ} (hn : 0 < n) (a : Word n) : (asDiagram a).Valid :=
  ⟨hn, spell_valid a⟩

private theorem movie_of_rel {n : ℕ} (hn : 0 < n) {a b : Word n}
    (h : ArtinRel n a b) (p q : Word n) :
    Movie (asDiagram (p * a * q)) (asDiagram (p * b * q)) 0 := by
  apply (Movie.refl _ (asDiagram_valid hn (p * a * q))).snoc (s := 0) (t := 0) _
    (asDiagram_valid hn (p * b * q))
  left
  cases h with
  | cancel a => simpa [asDiagram, spell, opposite] using Move.cancel n (spell p) (spell q) a.val
  | far a b h => simpa [asDiagram, spell] using Move.commute n (spell p) (spell q) a.val b.val h
  | three a b ha hb =>
    have hc : (a.val.toNat : ℤ) = a.val := Int.toNat_of_nonneg ha.le
    simpa [asDiagram, spell, hc, hb] using Move.braid n (spell p) (spell q) a.val.toNat

/-- Every equality in the Artin presentation is realized by a zero-cost movie
in any fixed valid word context. -/
theorem movie_of_braidValue_eq {n : ℕ} (hn : 0 < n) {a b : Word n}
    (h : braidValue a = braidValue b) (p q : Word n) :
    Movie ⟨n, spell (p * a * q)⟩ ⟨n, spell (p * b * q)⟩ 0 := by
  have he := congrArg (fun g : Braid n => (g : BraidMonoid n)) h
  change (braidValue a : BraidMonoid n) = (braidValue b : BraidMonoid n) at he
  simp only [coe_braidValue] at he
  have hr : ConGen.Rel (ArtinRel n) a b := PresentedMonoid.mk_eq_mk_iff.mp he
  clear h he
  change Movie (asDiagram _) (asDiagram _) 0
  induction hr generalizing p q with
  | of _ _ hab => exact movie_of_rel hn hab p q
  | refl a => exact Movie.refl _ (asDiagram_valid hn _)
  | symm _ ih => exact movie_reverse (ih p q)
  | trans _ _ ih ij => exact movie_comp (ih p q) (ij p q)
  | @mul a b c d _ _ ih ij =>
    have h₁ := ih p (c * q)
    have h₂ := ij (p * b) q
    simp only [mul_assoc] at h₁ h₂ ⊢
    exact movie_comp h₁ h₂

theorem movie_of_equal {n : ℕ} (hn : 0 < n) {a b : Word n} (e : braidValue a = braidValue b) :
    Movie (asDiagram a) (asDiagram b) 0 := by
  simpa only [one_mul, mul_one, asDiagram] using movie_of_braidValue_eq hn e 1 1

/-- Represent a conjugation by factoring a group element as a product and cycling its factors. -/
theorem movie_of_conjugate {n : ℕ} (hn : 0 < n) {a b : Word n}
    (h : IsConj (braidValue a) (braidValue b)) : Movie (asDiagram a) (asDiagram b) 0 := by
  obtain ⟨c, hc⟩ := isConj_iff.mp h
  obtain ⟨p, hp⟩ := braidValue_surjective c⁻¹
  obtain ⟨q, hq⟩ := braidValue_surjective (c * braidValue a)
  have h₁ : braidValue a = braidValue (p * q) := by simp [hp, hq]
  have h₂ : braidValue (q * p) = braidValue b := by simpa only [map_mul, hq, hp] using hc
  have step : Move (asDiagram (p * q)) (asDiagram (q * p)) 0 := by
    simpa only [asDiagram, spell_mul] using Move.cyclic n (spell p) (spell q)
  exact movie_comp ((movie_of_equal hn h₁).snoc (Or.inl step) (asDiagram_valid hn _))
    (movie_of_equal hn h₂)

def widen {n : ℕ} (a : Letter n) : Letter (n + 1) :=
  ⟨a.val, a.property.1, a.property.2.trans (Nat.lt_succ_self _)⟩

private def addStrandMonoid (n : ℕ) : BraidMonoid n →* BraidMonoid (n + 1) :=
  PresentedMonoid.lift (fun a : Letter n => PresentedMonoid.of _ (widen a)) (by
    intro x y h
    cases h with
    | cancel a => exact PresentedMonoid.mk_eq_mk_of_rel (ArtinRel.cancel (widen a))
    | far a b h => exact PresentedMonoid.mk_eq_mk_of_rel (ArtinRel.far (widen a) (widen b) h)
    | three a b ha hb =>
      exact PresentedMonoid.mk_eq_mk_of_rel (ArtinRel.three (widen a) (widen b) ha hb))

/-- Include the braid by adding a straight strand on the right. -/
def addStrand {n : ℕ} : Braid n →* Braid (n + 1) := Units.map (addStrandMonoid n)

theorem addStrand_crossing {n : ℕ} (a : Letter n) :
    addStrand (crossing a) = crossing (widen a) := Units.ext rfl

theorem addStrand_word {n : ℕ} (a : Word n) :
    addStrand (braidValue a) = braidValue (FreeMonoid.map widen a) := by
  induction a using FreeMonoid.inductionOn with
  | one => simp
  | of a => simp only [braidValue_of, addStrand_crossing, FreeMonoid.map_of]
  | mul a b ha hb => simp only [map_mul, ha, hb]

theorem spell_widen {n : ℕ} (a : Word n) : spell (FreeMonoid.map widen a) = spell a := by
  simp [spell, FreeMonoid.toList_map, List.map_map, Function.comp_def, widen]

abbrev BraidAtIndex := (n : ℕ+) × Braid n.val

/-- The classical two Markov operations on elements of the Artin braid groups. -/
inductive MarkovStep : BraidAtIndex → BraidAtIndex → Prop
  | conjugate (n : ℕ+) {a b : Braid n.val} (h : IsConj a b) : MarkovStep ⟨n, a⟩ ⟨n, b⟩
  | stabilize (n : ℕ+) (a : Braid n.val) (g : Letter (n.val + 1)) (hg : g.val.natAbs = n.val) :
      MarkovStep ⟨n, a⟩ ⟨⟨n.val + 1, by omega⟩, addStrand a * crossing g⟩

def toBraid (d : Diagram) (hd : d.Valid) : BraidAtIndex :=
  ⟨⟨d.strands, hd.1⟩, braidValue (readWord d.word hd.2)⟩

private noncomputable def representative {n : ℕ} (b : Braid n) : Word n :=
  (braidValue_surjective b).choose

private theorem value_representative {n : ℕ} (b : Braid n) : braidValue (representative b) = b :=
  (braidValue_surjective b).choose_spec

private noncomputable def displayBraid (x : BraidAtIndex) : Diagram := asDiagram (representative x.2)

private theorem movie_of_markovStep {a b : BraidAtIndex} (h : MarkovStep a b) :
    Movie (displayBraid a) (displayBraid b) 0 := by
  cases h with
  | @conjugate n a b h =>
    exact movie_of_conjugate n.property ((value_representative a).symm ▸
      (value_representative b).symm ▸ h)
  | stabilize n a g hg =>
    let w := representative a
    let w' := FreeMonoid.map widen w * FreeMonoid.of g
    have h' : braidValue w' = addStrand a * crossing g := by
      simp only [w', w, map_mul, braidValue_of, ← addStrand_word, value_representative]
    have step : Move (asDiagram w) (asDiagram w') 0 := by
      simpa only [asDiagram, w', spell_mul, spell_widen, show spell (FreeMonoid.of g) = [g.val]
        from rfl] using Move.stabilize n.val (spell w) g.val hg
    exact movie_comp ((Movie.refl _ (asDiagram_valid n.property w)).snoc (Or.inl step)
      (asDiagram_valid (Nat.succ_pos _) _))
      (movie_of_equal (Nat.succ_pos _) (h'.trans (value_representative _).symm))

private theorem display_movie_of_chain {x y : BraidAtIndex} (h : Relation.EqvGen MarkovStep x y) :
    Movie (displayBraid x) (displayBraid y) 0 := by
  induction h with
  | rel _ _ step => exact movie_of_markovStep step
  | refl x => exact Movie.refl _ (asDiagram_valid x.1.property (representative x.2))
  | symm _ _ _ ih => exact movie_reverse ih
  | trans _ _ _ _ _ ih₁ ih₂ => exact movie_comp ih₁ ih₂

/-- A classical Markov chain on group elements gives a movie on the original
integer lists, independently of the representatives used along the chain. -/
theorem movie_of_markovChain {a z : Diagram} (ha : a.Valid) (hz : z.Valid)
    (h : Relation.EqvGen MarkovStep (toBraid a ha) (toBraid z hz)) : Movie a z 0 := by
  have evalMovie (d : Diagram) (hd : d.Valid) : Movie d (displayBraid (toBraid d hd)) 0 := by
    have e := movie_of_equal hd.1 (value_representative (braidValue (readWord d.word hd.2))).symm
    have hd' : asDiagram (readWord d.word hd.2) = d := congrArg (Diagram.mk d.strands)
      (spell_readWord d.word hd.2)
    rw [hd'] at e
    exact e
  exact movie_comp (movie_comp (evalMovie a ha) (display_movie_of_chain h))
    (movie_reverse (evalMovie z hz))

open Relation

theorem braidValue_rel {n : ℕ} {a b : Word n} (h : ArtinRel n a b) : braidValue a = braidValue b :=
  Units.ext (by simpa only [coe_braidValue] using PresentedMonoid.mk_eq_mk_of_rel h)

theorem crossing_far {n : ℕ} (a b : Letter n) (h : a.val.natAbs + 1 < b.val.natAbs) :
    Commute (crossing a) (crossing b) := by
  simpa only [Commute, SemiconjBy, map_mul, braidValue_of] using braidValue_rel (ArtinRel.far a b h)

theorem crossing_three {n : ℕ} (a b : Letter n) (ha : 0 < a.val) (hb : b.val = a.val + 1) :
    crossing a * crossing b * crossing a = crossing b * crossing a * crossing b := by
  simpa only [map_mul, braidValue_of] using braidValue_rel (ArtinRel.three a b ha hb)

/-- A band joining the new strand to an old one can be inserted at a cut
between two factors. The connecting arc is transported by a braid on the old strands. -/
theorem markov_of_band_stabilization (n : ℕ+) (p q c : Braid n.val)
    (g : Letter (n.val + 1)) (hg : g.val.natAbs = n.val) :
    EqvGen MarkovStep ⟨n, p * q⟩ ⟨⟨n.val + 1, by omega⟩,
      addStrand p * (addStrand c * crossing g * (addStrand c)⁻¹) * addStrand q⟩ := by
  let a := c⁻¹ * q * p * c
  have first : MarkovStep ⟨n, p * q⟩ ⟨n, a⟩ := .conjugate n <|
    isConj_iff.mpr ⟨(p * c)⁻¹, by dsimp [a]; group⟩
  refine .trans _ _ _ (.rel _ _ first) (.trans _ _ _ (.rel _ _ (.stabilize n a g hg)) ?_)
  apply EqvGen.rel
  apply MarkovStep.conjugate
  apply isConj_iff.mpr
  refine ⟨(addStrand (c⁻¹ * q))⁻¹, ?_⟩
  change (addStrand (c⁻¹ * q))⁻¹ * (addStrand a * crossing g) * ((addStrand (c⁻¹ * q))⁻¹)⁻¹ =
    addStrand p * (addStrand c * crossing g * (addStrand c)⁻¹) * addStrand q
  simp [a, mul_assoc]

end Submission.Lib.ArtinMarkov
