import Submission.Obl.RankGraphFoldReduction
import Submission.Lib.FixedPriceRankInfrastructure.WordSaturation

set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSegment

open Submission.Obl.RankGraphFoldReduction.Core

local notation "flip" => Submission.Obl.RankGraphFoldReduction.Core.flip

variable {E V U O α : Type*}

abbrev Reduced (P : Word E) : Prop :=
  List.IsChain (fun d e : Letter E => d ≠ flip e) P

abbrev positive (L : List E) : Word E := L.map (fun e => (e, true))

abbrev labels (l : E → Letter α) (P : Word E) : Word α :=
  P.map (orientedLetter l)

@[simp] theorem labels_append (l : E → Letter α) (P Q : Word E) :
    labels l (P ++ Q) = labels l P ++ labels l Q := List.map_append

@[simp] theorem labels_positive (l : E → Letter α) (L : List E) :
    labels l (positive L) = L.map l := by
  simp [labels, orientedLetter, Function.comp_def]

@[simp] theorem labels_eq_readWalk (l : E → Letter α) (P : Word E) :
    labels l P = readWalk (fun e => [l e]) P := by
  exact (readWalk_unit l P).symm

@[simp] theorem labels_inverse (l : E → Letter α) (P : Word E) :
    labels l (inverseWord P) = inverseWord (labels l P) := by
  simp only [labels_eq_readWalk, readWalk_inverseWord]

@[simp] theorem positive_map_fst (L : List E) : (positive L).map Prod.fst = L := by
  simp [Function.comp_def]

 theorem walk_positive_sources {s t : E → V} {L : List E} {a b : V}
    (h : Walk s t (positive L) a b) (hne : L ≠ []) :
    L.map s = a :: L.dropLast.map t := by
  induction L generalizing a with
  | nil => contradiction
  | cons e L ih =>
    cases L with
    | nil => simpa [positive, source, target, Walk] using h.1.symm
    | cons f L =>
      obtain ⟨ha, ht⟩ := h
      have hrec := ih ht (by simp)
      simpa [positive, source, target, ha, List.dropLast_cons_cons] using
        congrArg (List.cons (s e)) hrec

 theorem walk_positive_targets {s t : E → V} {L : List E} {a b : V}
    (h : Walk s t (positive L) a b) (hne : L ≠ []) :
    L.map t = L.dropLast.map t ++ [b] := by
  induction L generalizing a with
  | nil => contradiction
  | cons e L ih =>
    cases L with
    | nil => simpa [positive, source, target, Walk] using h.2
    | cons f L =>
      have hrec := ih h.2 (by simp)
      simpa [List.dropLast_cons_cons] using congrArg (List.cons (t e)) hrec

/-- The subdivision data relevant to paths; the old vertices are `i U`. -/
structure Subdivision (s t : E → V) (i : U → V) (arcs : O → List E)
    (a b : O → U) : Prop where
  nonempty : ∀ e, arcs e ≠ []
  cover : ∀ f, ∃ e, f ∈ arcs e
  edges_nodup : ∀ e, (arcs e).Nodup
  edges_disjoint : ∀ e f, e ≠ f → ∀ z ∈ arcs e, z ∉ arcs f
  walk : ∀ e, Walk s t (positive (arcs e)) (i (a e)) (i (b e))
  interior_nodup : ∀ e, ((arcs e).dropLast.map t).Nodup
  interior_old : ∀ e z, z ∈ (arcs e).dropLast.map t → ∀ u, z ≠ i u
  interior_disjoint : ∀ e f, e ≠ f → ∀ z ∈ (arcs e).dropLast.map t,
    z ∉ (arcs f).dropLast.map t

namespace Subdivision

variable {s t : E → V} {i : U → V} {arcs : O → List E} {a b : O → U}
variable (S : Subdivision s t i arcs a b)

include S

 theorem sources (e : O) : (arcs e).map s = i (a e) :: (arcs e).dropLast.map t :=
  walk_positive_sources (S.walk e) (S.nonempty e)

 theorem targets (e : O) : (arcs e).map t = (arcs e).dropLast.map t ++ [i (b e)] :=
  walk_positive_targets (S.walk e) (S.nonempty e)

 theorem targets_nodup (e : O) : ((arcs e).map t).Nodup := by
  rw [S.targets e]
  apply List.Nodup.append
  · exact S.interior_nodup e
  · simp
  · intro z hz hz'
    have hz' : z = i (b e) := by simpa using hz'
    exact S.interior_old e z hz (b e) hz'

 theorem sources_nodup (e : O) : ((arcs e).map s).Nodup := by
  rw [S.sources e]
  exact List.nodup_cons.mpr ⟨fun h => S.interior_old e _ h (a e) rfl,
    S.interior_nodup e⟩

 theorem incoming_unique {e : O} {f : E} (hf : f ∈ (arcs e).dropLast)
    {g : E} (h : t g = t f) : g = f := by
  classical
  obtain ⟨d, hd⟩ := S.cover g
  have hfz : t f ∈ (arcs e).dropLast.map t := List.mem_map.mpr ⟨f,hf,rfl⟩
  have hgz : t g ∈ (arcs d).map t := List.mem_map.mpr ⟨g,hd,rfl⟩
  rw [S.targets d] at hgz
  rcases List.mem_append.mp hgz with hg | hg
  · have hde : d = e := by
      by_contra hne
      exact S.interior_disjoint e d (Ne.symm hne) _ hfz (h ▸ hg)
    subst d
    exact List.inj_on_of_nodup_map (S.targets_nodup e) hd
      (List.dropLast_subset _ hf) h
  · have hg : t g = i (b d) := by simpa using hg
    exact False.elim (S.interior_old e _ hfz (b d) (h.symm.trans hg))

 theorem source_internal_of_tail {e : O} {f : E} (hf : f ∈ (arcs e).tail) :
    s f ∈ (arcs e).dropLast.map t := by
  have hmem : s f ∈ (arcs e).tail.map s := List.mem_map.mpr ⟨f,hf,rfl⟩
  have heq := congrArg List.tail (S.sources e)
  simp only [← List.map_tail, List.tail_cons] at heq
  exact heq ▸ hmem

 theorem outgoing_unique {e : O} {f : E} (hf : f ∈ (arcs e).tail)
    {g : E} (h : s g = s f) : g = f := by
  classical
  obtain ⟨d, hd⟩ := S.cover g
  have hfz := S.source_internal_of_tail hf
  have hgz : s g ∈ (arcs d).map s := List.mem_map.mpr ⟨g,hd,rfl⟩
  rw [S.sources d] at hgz
  rcases List.mem_cons.mp hgz with hg | hg
  · exact False.elim (S.interior_old e _ hfz (a d) (h.symm.trans hg))
  · have hde : d = e := by
      by_contra hne
      exact S.interior_disjoint e d (Ne.symm hne) _ hfz (h ▸ hg)
    subst d
    exact List.inj_on_of_nodup_map (S.sources_nodup e) hd
      (List.tail_subset _ hf) h

end Subdivision
end Submission.Obl.RankGraphPrivateSegment
