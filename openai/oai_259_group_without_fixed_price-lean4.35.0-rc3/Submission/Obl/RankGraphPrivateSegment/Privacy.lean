import Submission.Obl.RankGraphPrivateSegment.Finite

set_option autoImplicit false

namespace Submission.Obl.RankGraphPrivateSegment

open Submission.Obl.RankGraphFoldReduction.Core

local notation "flip" => Submission.Obl.RankGraphFoldReduction.Core.flip

variable {E V U O : Type*}

/-- The isolation certificate used in the surgery step. -/
def PrivatePath (s t : E → V) (p a b : V) (I : Word E) : Prop :=
  (I.map Prod.fst).Nodup ∧ (I.dropLast.map (target s t)).Nodup ∧
  (∀ z ∈ I.dropLast.map (target s t), z ≠ a ∧ z ≠ b ∧ z ≠ p) ∧
  ∀ e, s e ∈ I.dropLast.map (target s t) ∨ t e ∈ I.dropLast.map (target s t) →
    e ∈ I.map Prod.fst

 theorem mem_dropLast_pair {J : List E} {f : E} (hf : f ∈ J.dropLast) :
    ∃ (L : List E) (g : E) (T : List E), J = L ++ f :: g :: T := by
  induction J with
  | nil => simp at hf
  | cons e J ih =>
    cases J with
    | nil => simp at hf
    | cons g J =>
      simp only [List.dropLast_cons_cons, List.mem_cons] at hf
      rcases hf with rfl | hf
      · exact ⟨[],g,J,rfl⟩
      · obtain ⟨L,g,T,heq⟩ := ih hf
        exact ⟨e :: L,g,T,by simp [heq]⟩

 theorem fst_flip (P : Word E) : (P.map flip).map Prod.fst = P.map Prod.fst := by
  simp only [List.map_map, Function.comp_def,
    Submission.Obl.RankGraphFoldReduction.Core.flip]

 theorem interior_flip (s t : E → V) (P : Word E) :
    (P.map flip).dropLast.map (target s t) = P.dropLast.map (target t s) := by
  rw [← List.map_dropLast, List.map_map]
  congr 1
  funext d
  rcases d with ⟨e,c⟩
  cases c <;> rfl

 theorem private_flip {s t : E → V} {p a b : V} {P : Word E}
    (h : PrivatePath t s p a b P) : PrivatePath s t p a b (P.map flip) := by
  unfold PrivatePath at h ⊢
  rw [fst_flip, interior_flip]
  exact ⟨h.1,h.2.1,h.2.2.1,fun e he => h.2.2.2 e he.symm⟩


namespace Subdivision

variable {s t : E → V} {i : U → V} {arcs : O → List E} {a b : O → U}
variable (S : Subdivision s t i arcs a b)
include S

 theorem interior_pair {e : O} {J : List E} (hJ : J <:+: arcs e)
    {f : E} (hf : f ∈ J.dropLast) :
    ∃ g : E, g ∈ J ∧ f ∈ (arcs e).dropLast ∧
      g ∈ (arcs e).tail ∧ t f = s g := by
  obtain ⟨L,g,T,hJT⟩ := mem_dropLast_pair hf
  obtain ⟨pre,post,heq⟩ := hJ
  have he : arcs e = (pre ++ L) ++ f :: g :: (T ++ post) := by
    rw [← heq,hJT]
    simp only [List.append_assoc, List.cons_append]
  refine ⟨g, by simp [hJT], ?_, ?_, S.adjacent he⟩
  · simp only [he, List.dropLast_append_cons, List.dropLast_cons_cons]
    simp
  · cases hpre : pre ++ L with
    | nil => simp [he,hpre]
    | cons h H => simp [he,hpre]

 theorem private_positive {e : O} {J : List E} {c d : V} (p : U)
    (hJ : J <:+: arcs e) (hne : J ≠ [])
    (hw : Walk s t (positive J) c d) : PrivatePath s t (i p) c d (positive J) := by
  have hedges : J.Nodup := hJ.sublist.nodup (S.edges_nodup e)
  have hsources : (J.map s).Nodup := (hJ.sublist.map s).nodup (S.sources_nodup e)
  have htargets : (J.map t).Nodup := (hJ.sublist.map t).nodup (S.targets_nodup e)
  have hsource := walk_positive_sources hw hne
  have htarget := walk_positive_targets hw hne
  have hc : c ∉ J.dropLast.map t := by
    rw [hsource] at hsources
    exact (List.nodup_cons.mp hsources).1
  have hd : d ∉ J.dropLast.map t := by
    rw [htarget] at htargets
    exact fun h => (List.nodup_append.mp htargets).2.2 d h d (by simp) rfl
  have hnodup : (J.dropLast.map t).Nodup :=
    ((List.dropLast_sublist J).map t).nodup htargets
  have hvertices : (positive J).dropLast.map (target s t) = J.dropLast.map t := by
    simp [positive, ← List.map_dropLast, List.map_map, Function.comp_def, target]
  refine ⟨?_, hvertices ▸ hnodup, ?_, ?_⟩
  · rw [positive_map_fst]
    exact hedges
  · intro z hz
    rw [hvertices] at hz
    obtain ⟨f,hf,rfl⟩ := List.mem_map.mp hz
    obtain ⟨g,hg,hf',hg',hfg⟩ := S.interior_pair hJ hf
    exact ⟨fun h => hc (h ▸ List.mem_map.mpr ⟨f,hf,rfl⟩),
      fun h => hd (h ▸ List.mem_map.mpr ⟨f,hf,rfl⟩),
      S.interior_old e _ (List.mem_map.mpr ⟨f,hf',rfl⟩) p⟩
  · intro h hh
    simp only [hvertices, positive_map_fst] at hh ⊢
    rcases hh with hh | hh
    · obtain ⟨f,hf,hfh⟩ := List.mem_map.mp hh
      obtain ⟨g,hg,hf',hg',hfg⟩ := S.interior_pair hJ hf
      have heq : h = g := S.outgoing_unique hg' (hfh.symm.trans hfg)
      exact heq ▸ hg
    · obtain ⟨f,hf,hfh⟩ := List.mem_map.mp hh
      have hf' := (S.interior_pair hJ hf).choose_spec.2.1
      have heq : h = f := S.incoming_unique hf' hfh.symm
      exact heq ▸ List.dropLast_subset _ hf

 theorem private_positive_infix {e : O} {I : Word E} {c d : V} (p : U)
    (hI : I <:+: positive (arcs e)) (hne : I ≠ [])
    (hw : Walk s t I c d) : PrivatePath s t (i p) c d I := by
  obtain ⟨J,hJ,rfl⟩ := List.infix_map_iff.mp hI
  exact S.private_positive p hJ (by simpa using hne) hw

 theorem private_oriented {e : Letter O} {I : Word E} {c d : V} (p : U)
    (hI : I <:+: orientedWord (fun e => positive (arcs e)) e)
    (hne : I ≠ []) (hw : Walk s t I c d) : PrivatePath s t (i p) c d I := by
  rcases e with ⟨e,o⟩
  cases o
  · have hI' : I <:+: (positive (arcs e).reverse).map flip := by
      rw [flip_positive_reverse]
      exact hI
    obtain ⟨K,hK,rfl⟩ := List.infix_map_iff.mp hI'
    have hKne : K ≠ [] := by simpa using hne
    have hKw := (walk_flip_iff s t K c d).mp hw
    exact private_flip (S.reversed.private_positive_infix p hK hKne hKw)
  · exact S.private_positive_infix p hI hne hw


end Subdivision
end Submission.Obl.RankGraphPrivateSegment
