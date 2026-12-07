import Mathlib
import Submission.Lib.HS304LocalInterfaces
import Submission.Seed.HSPort.hs_newman.Degree

/-!
# Compact finite polyhedra and mapping telescopes

The finite-stage part of the odd-sphere killing argument uses only compactness.
This file constructs the telescope of a sequence of self-maps and its height.
-/

namespace Submission.Obl.hs304_finite_odd_sphere_killing

open Set unitInterval

universe u

theorem isCompact_space {E : Type u} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    IsCompact K.space :=
  hK.isCompact_biUnion fun s _ => s.finite_toSet.isCompact_convexHull ℝ

theorem compactSpace_space {E : Type u} [TopologicalSpace E] [AddCommGroup E]
    [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]
    (K : Geometry.SimplicialComplex ℝ E) (hK : K.faces.Finite) :
    CompactSpace K.space :=
  isCompact_iff_compactSpace.mp (isCompact_space K hK)

variable {S : Type u} [TopologicalSpace S]

/-- The composite of `m` consecutive bonding maps, starting at stage `k`. -/
def advance (f : ℕ → C(S, S)) : ℕ → ℕ → C(S, S)
  | _, 0 => ContinuousMap.id S
  | k, m + 1 => (advance f (k + 1) m).comp (f k)

@[simp] theorem advance_zero (f : ℕ → C(S, S)) (k : ℕ) :
    advance f k 0 = ContinuousMap.id S := rfl

@[simp] theorem advance_succ (f : ℕ → C(S, S)) (k m : ℕ) :
    advance f k (m + 1) = (advance f (k + 1) m).comp (f k) := rfl

/-- Adjacent cylinders are glued using the bonding map at their common end. -/
def telescopeRel (f : ℕ → C(S, S)) (p q : ℕ × (I × S)) : Prop :=
  ∃ (k : ℕ) (x : S), p = (k, 1, x) ∧ q = (k + 1, 0, f k x)

/-- The mapping telescope, with the quotient topology. -/
abbrev Telescope (f : ℕ → C(S, S)) := Quot (telescopeRel f)

/-- The canonical map from the disjoint cylinders to the telescope. -/
def telescopeMk (f : ℕ → C(S, S)) : C(ℕ × (I × S), Telescope f) :=
  ⟨Quot.mk (telescopeRel f), continuous_quot_mk⟩

theorem isQuotientMap_telescopeMk (f : ℕ → C(S, S)) :
    Topology.IsQuotientMap (telescopeMk f) :=
  isQuotientMap_quot_mk

/-- The inclusion of the sphere at the beginning of a cylinder. -/
def telescopeInclusion (f : ℕ → C(S, S)) (k : ℕ) : C(S, Telescope f) :=
  (telescopeMk f).comp ⟨fun x => (k, 0, x), by fun_prop⟩

/-- A cylinder supplies the homotopy expressing the bonding relation. -/
def telescopeBondingHomotopy (f : ℕ → C(S, S)) (k : ℕ) :
    (telescopeInclusion f k).Homotopy ((telescopeInclusion f (k + 1)).comp (f k)) where
  toFun z := telescopeMk f (k, z.1, z.2)
  continuous_toFun := (telescopeMk f).continuous.comp (by fun_prop)
  map_zero_left _ := rfl
  map_one_left x := Quot.sound ⟨k, x, rfl, rfl⟩

/-- The initial stage map and any finite later composite agree up to homotopy
after inclusion into the telescope. -/
theorem telescopeInclusion_homotopic_advance (f : ℕ → C(S, S)) (k m : ℕ) :
    (telescopeInclusion f k).Homotopic
      ((telescopeInclusion f (k + m)).comp (advance f k m)) := by
  induction m generalizing k with
  | zero => simpa using (ContinuousMap.Homotopic.refl (telescopeInclusion f k))
  | succ m ih =>
      have h := (show (telescopeInclusion f k).Homotopic
          ((telescopeInclusion f (k + 1)).comp (f k)) from
          ⟨telescopeBondingHomotopy f k⟩).trans
        ((ih (k + 1)).comp (ContinuousMap.Homotopic.refl (f k)))
      simpa [advance_succ, ContinuousMap.comp_assoc, Nat.add_assoc, Nat.add_comm,
        Nat.add_left_comm] using h

private def cylinderHeight (p : ℕ × (I × S)) : ℝ := p.1 + p.2.1

private theorem cylinderHeight_rel (f : ℕ → C(S, S))
    {p q : ℕ × (I × S)} (hpq : telescopeRel f p q) :
    cylinderHeight p = cylinderHeight q := by
  rcases hpq with ⟨k, x, rfl, rfl⟩
  simp [cylinderHeight]

/-- The usual real-valued height on a mapping telescope. -/
def telescopeHeight (f : ℕ → C(S, S)) : C(Telescope f, ℝ) where
  toFun := Quot.lift cylinderHeight (fun _ _ h => cylinderHeight_rel f h)
  continuous_toFun := continuous_quot_lift _ <| by
    exact ((continuous_of_discreteTopology : Continuous (fun n : ℕ => (n : ℝ))).comp
      continuous_fst).add (continuous_subtype_val.comp (continuous_fst.comp continuous_snd))

@[simp] theorem telescopeHeight_mk (f : ℕ → C(S, S)) (p : ℕ × (I × S)) :
    telescopeHeight f (telescopeMk f p) = p.1 + p.2.1 := rfl

@[simp] theorem telescopeHeight_inclusion (f : ℕ → C(S, S)) (k : ℕ) (x : S) :
    telescopeHeight f (telescopeInclusion f k x) = k := by
  simp [telescopeInclusion, telescopeHeight_mk]

private noncomputable def cylinderCollapse (f : ℕ → C(S, S)) (n : ℕ)
    (p : ℕ × (I × S)) : Option S := by
  classical
  exact if cylinderHeight p < (n : ℝ) + 1 then
    some (advance f p.1 (n - p.1) p.2.2) else none

private theorem cylinderCollapse_rel (f : ℕ → C(S, S)) (n : ℕ)
    {p q : ℕ × (I × S)} (hpq : telescopeRel f p q) :
    cylinderCollapse f n p = cylinderCollapse f n q := by
  classical
  rcases hpq with ⟨k, x, rfl, rfl⟩
  by_cases hk : k < n
  · have hsub : n - k = (n - (k + 1)) + 1 := by omega
    simp [cylinderCollapse, cylinderHeight, hk, hsub]
  · simp [cylinderCollapse, cylinderHeight, hk]

private noncomputable def telescopeCollapse (f : ℕ → C(S, S)) (n : ℕ) :
    Telescope f → Option S :=
  Quot.lift (cylinderCollapse f n) (fun _ _ h => cylinderCollapse_rel f n h)

private theorem telescopeCollapse_isSome (f : ℕ → C(S, S)) (n : ℕ)
    (q : Telescope f) (hq : telescopeHeight f q < (n : ℝ) + 1) :
    (telescopeCollapse f n q).isSome = true := by
  induction q using Quot.inductionOn with
  | h p =>
      change cylinderHeight p < (n : ℝ) + 1 at hq
      simp [telescopeCollapse, cylinderCollapse, hq]

private noncomputable def telescopeRetractionFun (f : ℕ → C(S, S)) (n : ℕ)
    (q : {q : Telescope f | telescopeHeight f q < (n : ℝ) + 1}) : S :=
  (telescopeCollapse f n q).get (telescopeCollapse_isSome f n q q.property)

private theorem telescopeRetractionFun_mk (f : ℕ → C(S, S)) (n : ℕ)
    (p : ℕ × (I × S)) (hp : telescopeHeight f (telescopeMk f p) < (n : ℝ) + 1) :
    telescopeRetractionFun f n ⟨telescopeMk f p, hp⟩ =
      advance f p.1 (n - p.1) p.2.2 := by
  change cylinderHeight p < (n : ℝ) + 1 at hp
  change (cylinderCollapse f n p).get _ = _
  simp only [cylinderCollapse, ite_eq_left hp, Option.get_some]

/-- Collapse every cylinder below height `n + 1` to the sphere at stage `n`.
The open upper bound ensures that this is a quotient of open subspaces. -/
noncomputable def telescopeRetraction (f : ℕ → C(S, S)) (n : ℕ) :
    C({q : Telescope f | telescopeHeight f q < (n : ℝ) + 1}, S) where
  toFun := telescopeRetractionFun f n
  continuous_toFun := by
    apply ((isQuotientMap_telescopeMk f).restrictPreimage_isOpen
      (isOpen_lt (telescopeHeight f).continuous continuous_const)).continuous_iff.mpr
    have hc : Continuous (fun p : ℕ × (I × S) => advance f p.1 (n - p.1) p.2.2) :=
      continuous_prod_of_discrete_left.mpr fun k =>
        (advance f k (n - k)).continuous.comp continuous_snd
    exact (hc.comp continuous_subtype_val).congr fun p =>
      (telescopeRetractionFun_mk f n p p.property).symm

@[simp] theorem telescopeRetraction_mk (f : ℕ → C(S, S)) (n : ℕ)
    (p : ℕ × (I × S)) (hp : telescopeHeight f (telescopeMk f p) < (n : ℝ) + 1) :
    telescopeRetraction f n ⟨telescopeMk f p, hp⟩ =
      advance f p.1 (n - p.1) p.2.2 :=
  telescopeRetractionFun_mk f n p hp

@[simp] theorem telescopeRetraction_inclusion (f : ℕ → C(S, S)) (n : ℕ) (x : S)
    (hx : telescopeHeight f (telescopeInclusion f 0 x) < (n : ℝ) + 1) :
    telescopeRetraction f n ⟨telescopeInclusion f 0 x, hx⟩ = advance f 0 n x := by
  convert telescopeRetraction_mk f n (0, 0, x) hx using 1
  rfl

/-- A compact source detects nullhomotopy in a finite stage of a telescope.
Including the terminal constant in the compact set handles the empty source too. -/
theorem nullhomotopic_advance_of_telescope {X : Type*} [TopologicalSpace X]
    [CompactSpace X] (f : ℕ → C(S, S)) (g : C(X, S))
    (h : ((telescopeInclusion f 0).comp g).Nullhomotopic) :
    ∃ n : ℕ, ((advance f 0 n).comp g).Nullhomotopic := by
  obtain ⟨c, ⟨H⟩⟩ := h
  have hcpt : IsCompact (insert c (Set.range H)) := (isCompact_range H.continuous).insert c
  obtain ⟨b, hb⟩ := hcpt.bddAbove_image (telescopeHeight f).continuous.continuousOn
  obtain ⟨n, hn⟩ := exists_nat_gt b
  have hbound {q : Telescope f} (hq : q ∈ insert c (Set.range H)) :
      telescopeHeight f q < (n : ℝ) + 1 := by
    have hle : telescopeHeight f q ≤ b := hb (Set.mem_image_of_mem _ hq)
    linarith
  have hc : telescopeHeight f c < (n : ℝ) + 1 := hbound (Set.mem_insert c _)
  have hH (z : I × X) : telescopeHeight f (H z) < (n : ℝ) + 1 :=
    hbound (Set.mem_insert_of_mem c (Set.mem_range_self z))
  have hinc (x : S) : telescopeHeight f (telescopeInclusion f 0 x) < (n : ℝ) + 1 := by
    rw [telescopeHeight_inclusion]
    exact_mod_cast Nat.zero_lt_succ n
  let H' : C(I × X, {q : Telescope f | telescopeHeight f q < (n : ℝ) + 1}) :=
    ⟨fun z => ⟨H z, hH z⟩, H.continuous.subtype_mk hH⟩
  let F : C(I × X, S) :=
    (telescopeRetraction f n).comp H'
  refine ⟨n, telescopeRetraction f n ⟨c, hc⟩, ⟨{
    toContinuousMap := F
    map_zero_left := ?_
    map_one_left := ?_ }⟩⟩
  · intro x
    change telescopeRetraction f n ⟨H (0, x), hH (0, x)⟩ = advance f 0 n (g x)
    have hzero : (⟨H (0, x), hH (0, x)⟩ :
        {q : Telescope f | telescopeHeight f q < (n : ℝ) + 1}) =
        ⟨telescopeInclusion f 0 (g x), hinc (g x)⟩ :=
      Subtype.ext (H.apply_zero x)
    rw [hzero, telescopeRetraction_inclusion]
  · intro x
    change telescopeRetraction f n ⟨H (1, x), hH (1, x)⟩ =
      telescopeRetraction f n ⟨c, hc⟩
    congr 1
    exact Subtype.ext (H.apply_one x)

/-- Nullhomotopy of a map from a compact source in the telescope is exactly
nullhomotopy after finitely many bonding maps. -/
theorem telescope_nullhomotopic_iff {X : Type*} [TopologicalSpace X] [CompactSpace X]
    (f : ℕ → C(S, S)) (g : C(X, S)) :
    ((telescopeInclusion f 0).comp g).Nullhomotopic ↔
      ∃ n : ℕ, ((advance f 0 n).comp g).Nullhomotopic := by
  refine ⟨nullhomotopic_advance_of_telescope f g, ?_⟩
  rintro ⟨n, hn⟩
  have hi : ((telescopeInclusion f 0).comp g).Homotopic
      ((telescopeInclusion f n).comp ((advance f 0 n).comp g)) := by
    simpa only [Nat.zero_add, ContinuousMap.comp_assoc] using
      (telescopeInclusion_homotopic_advance f 0 n).comp (ContinuousMap.Homotopic.refl g)
  obtain ⟨y, hy⟩ := hn.comp_right (telescopeInclusion f n)
  exact ⟨y, hi.trans hy⟩

open Submission.Seed.HSPort.hs_newman

section Degree

variable {S : Type} [TopologicalSpace S]

/-- A finite composite retains nonzero integral degree. -/
theorem homologicalDegree_advance_ne_zero {d : ℕ} (e : HomologyCoordinate S d)
    (f : ℕ → C(S, S)) (hf : ∀ k, homologicalDegree e e (f k) ≠ 0) (k m : ℕ) :
    homologicalDegree e e (advance f k m) ≠ 0 := by
  induction m generalizing k with
  | zero => simp
  | succ m ih =>
      rw [advance_succ, homologicalDegree_comp]
      exact mul_ne_zero (ih (k + 1)) (hf k)

/-- The telescope-to-finite-stage argument with the degree condition retained. -/
theorem killing_of_telescope {X : Type*} [TopologicalSpace X] [CompactSpace X]
    {d : ℕ} (e : HomologyCoordinate S d) (f : ℕ → C(S, S))
    (hf : ∀ k, homologicalDegree e e (f k) ≠ 0) (g : C(X, S))
    (h : ((telescopeInclusion f 0).comp g).Nullhomotopic) :
    ∃ D : C(S, S), homologicalDegree e e D ≠ 0 ∧ (D.comp g).Nullhomotopic := by
  obtain ⟨n, hn⟩ := nullhomotopic_advance_of_telescope f g h
  exact ⟨advance f 0 n, homologicalDegree_advance_ne_zero e f hf 0 n, hn⟩

end Degree

end Submission.Obl.hs304_finite_odd_sphere_killing
