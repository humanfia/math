-- Developed on o086 by x0308; offered to o115 from commit 6411ba8.
import Submission.Obl.hs304_sequential_colimit_homotopy_stabilization.SequentialColimit
import Submission.Obl.hs304_sequential_colimit_homotopy_stabilization.BasedPi

/-!
# Homotopy groups of closed sequential colimits

Compact representatives and compact relative homotopies factor through stages.
Thus low-degree stage bijections induce colimit bijections, while zero transition
maps in a positive degree force that colimit homotopy group to vanish.
-/
open CategoryTheory Limits Topology
open scoped Topology.Homotopy
universe u
namespace Submission.Obl.hs304_sequential_colimit_homotopy_stabilization

variable (F : ℕ ⥤ TopCat.{u})

noncomputable abbrev colimitPiMap (m N n : ℕ) (h : N ≤ n) (x : F.obj N) :
    HomotopyGroup.Pi m (F.obj n) (F.map (homOfLE h) x) →
      HomotopyGroup.Pi m (colimit F : TopCat.{u}) (colimit.ι F N x) :=
  basedPiMap m (colimit.ι F n).hom (F.map (homOfLE h) x) (colimit.ι F N x)
    (colimit_ι_comp F N n h x)

lemma colimit_pi_cocone (m N n : ℕ) (h : N ≤ n) (x : F.obj N) :
    HomotopyGroup.inducedMap m x (colimit.ι F N).hom =
      colimitPiMap F m N n h x ∘ HomotopyGroup.inducedMap m x (F.map (homOfLE h)).hom := by
  funext a
  refine Quotient.inductionOn a (fun p => ?_)
  apply congrArg Quotient.mk'
  ext t
  exact (colimit_ι_comp F N n h (p t)).symm

lemma colimit_genLoop_factors [∀ n : ℕ, T1Space (F.obj n)]
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h)))
    (m N : ℕ) (x : F.obj N)
    (p : GenLoop (Fin m) (colimit F : TopCat.{u}) (colimit.ι F N x)) :
    ∃ (n : ℕ) (h : N ≤ n) (s : GenLoop (Fin m) (F.obj n) (F.map (homOfLE h) x)),
      GenLoop.inducedMap' m
        (basedMap (colimit.ι F n).hom (F.map (homOfLE h) x) (colimit.ι F N x)
          (colimit_ι_comp F N n h x)) s = p := by
  obtain ⟨n, hn, g, hg⟩ := compact_map_factors_colimit_after F hF p.val N
  have hs : ∀ t ∈ Cube.boundary (Fin m), g t = F.map (homOfLE hn) x := by
    intro t ht
    apply colimit_ι_injective F (fun i j h => (hF i j h).injective) n
    exact (hg t).trans ((p.property t ht).trans (colimit_ι_comp F N n hn x).symm)
  refine ⟨n, hn, ⟨g, hs⟩, ?_⟩
  ext t
  exact hg t

lemma colimit_pi_factors [∀ n : ℕ, T1Space (F.obj n)]
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h)))
    (m N : ℕ) (x : F.obj N)
    (a : HomotopyGroup.Pi m (colimit F : TopCat.{u}) (colimit.ι F N x)) :
    ∃ (n : ℕ) (h : N ≤ n)
      (b : HomotopyGroup.Pi m (F.obj n) (F.map (homOfLE h) x)),
      colimitPiMap F m N n h x b = a := by
  refine Quotient.inductionOn a (fun p => ?_)
  obtain ⟨n, hn, s, hs⟩ := colimit_genLoop_factors F hF m N x p
  exact ⟨n, hn, ⟦s⟧, congrArg Quotient.mk' hs⟩

lemma colimit_pi_surjective [∀ n : ℕ, T1Space (F.obj n)]
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h)))
    (m N : ℕ) (x : F.obj N)
    (hstage : ∀ (n : ℕ) (h : N ≤ n),
      Function.Surjective (HomotopyGroup.inducedMap m x (F.map (homOfLE h)).hom)) :
    Function.Surjective (HomotopyGroup.inducedMap m x (colimit.ι F N).hom) := by
  intro a
  obtain ⟨n, hn, b, hb⟩ := colimit_pi_factors F hF m N x a
  obtain ⟨c, hc⟩ := hstage n hn b
  refine ⟨c, ?_⟩
  exact (congrFun (colimit_pi_cocone F m N n hn x) c).trans
    ((congrArg (colimitPiMap F m N n hn x) hc).trans hb)

lemma colimit_pi_injective [∀ n : ℕ, T1Space (F.obj n)]
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h)))
    (m N : ℕ) (x : F.obj N)
    (hstage : ∀ (n : ℕ) (h : N ≤ n),
      Function.Injective (HomotopyGroup.inducedMap m x (F.map (homOfLE h)).hom)) :
    Function.Injective (HomotopyGroup.inducedMap m x (colimit.ι F N).hom) := by
  intro a b hab
  revert hab
  refine Quotient.inductionOn₂ a b (fun p q => ?_)
  intro hab
  have H : GenLoop.Homotopic
      (GenLoop.inducedMap m x (colimit.ι F N).hom p)
      (GenLoop.inducedMap m x (colimit.ι F N).hom q) := Quotient.exact hab
  obtain ⟨n, hn, G, hG⟩ := compact_map_factors_colimit_after F hF H.some.toContinuousMap N
  let fn := (F.map (homOfLE hn)).hom
  let p' := GenLoop.inducedMap m x fn p
  let q' := GenLoop.inducedMap m x fn q
  have H' : p'.val.HomotopicRel q'.val (Cube.boundary (Fin m)) := by
    refine ⟨{ toContinuousMap := G
              map_zero_left := ?_
              map_one_left := ?_
              prop' := ?_ }⟩
    · intro t
      apply colimit_ι_injective F (fun i j h => (hF i j h).injective) n
      exact (hG (0, t)).trans ((H.some.apply_zero t).trans (colimit_ι_comp F N n hn (p t)).symm)
    · intro t
      apply colimit_ι_injective F (fun i j h => (hF i j h).injective) n
      exact (hG (1, t)).trans ((H.some.apply_one t).trans (colimit_ι_comp F N n hn (q t)).symm)
    · intro t y hy
      apply colimit_ι_injective F (fun i j h => (hF i j h).injective) n
      exact (hG (t, y)).trans ((H.some.eq_fst t hy).trans (colimit_ι_comp F N n hn (p y)).symm)
  exact hstage n hn (Quotient.sound H')

lemma pi_bijective_maps_of_step (q : ℕ)
    (hstep : ∀ (n : ℕ) (x : F.obj n), Function.Bijective
      (Submission.Lib.HS304HomotopyMaps.inducedMapHom q x
        (F.map (homOfLE (Nat.le_succ n))).hom))
    (i j : ℕ) (h : i ≤ j) (x : F.obj i) :
    Function.Bijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom q x
      (F.map (homOfLE h)).hom) := by
  induction j, h using Nat.le_induction with
  | base =>
    have hid : F.map (homOfLE (le_refl i)) = 𝟙 _ := by simp
    rw [hid]
    change Function.Bijective (Submission.Lib.HS304HomotopyMaps.inducedMapHom q x (ContinuousMap.id _))
    rw [Submission.Lib.HS304HomotopyMaps.inducedMapHom_id]
    exact Function.bijective_id
  | @succ j hij ih =>
    have hcomp : (F.map (homOfLE (Nat.le_succ_of_le hij))).hom =
        (F.map (homOfLE (Nat.le_succ j))).hom.comp (F.map (homOfLE hij)).hom := by
      ext t
      exact ConcreteCategory.congr_hom (F.map_comp (homOfLE hij) (homOfLE (Nat.le_succ j))) t
    rw [hcomp, Submission.Lib.HS304HomotopyMaps.inducedMapHom_comp]
    exact (hstep j _).comp ih

lemma colimit_pi_subsingleton_of_step_zero [∀ n : ℕ, T1Space (F.obj n)]
    (hF : ∀ (i j : ℕ) (h : i ≤ j), IsClosedEmbedding (F.map (homOfLE h))) (q : ℕ)
    (hzero : ∀ (n : ℕ) (x : F.obj n) (a : HomotopyGroup.Pi (q + 1) (F.obj n) x),
      Submission.Lib.HS304HomotopyMaps.inducedMapHom q x
        (F.map (homOfLE (Nat.le_succ n))).hom a = 1)
    (w : (colimit F : TopCat.{u})) :
    Subsingleton (HomotopyGroup.Pi (q + 1) (colimit F : TopCat.{u}) w) := by
  have hc := isColimitOfPreserves (forget TopCat) (colimit.isColimit F)
  obtain ⟨N, x, rfl⟩ := Types.jointly_surjective_of_isColimit hc w
  have htrivial (a : HomotopyGroup.Pi (q + 1) (colimit F : TopCat.{u}) (colimit.ι F N x)) : a = 1 := by
    obtain ⟨n, hn, c, hc⟩ := colimit_pi_factors F hF (q + 1) N x a
    rw [← hc]
    let y := F.map (homOfLE hn) x
    let f := (F.map (homOfLE (Nat.le_succ n))).hom
    let g := (colimit.ι F (n + 1)).hom
    have hcomp : g.comp f = (colimit.ι F n).hom := by
      ext t
      exact colimit_ι_comp F n (n + 1) (Nat.le_succ n) t
    have hpoint : g (f y) = colimit.ι F N x :=
      (colimit_ι_comp F n (n + 1) (Nat.le_succ n) y).trans (colimit_ι_comp F N n hn x)
    change basedPiMap (q + 1) (colimit.ι F n).hom y (colimit.ι F N x) _ c = 1
    have hreplace := basedPiMap_congr (q + 1) hcomp.symm y (colimit.ι F N x)
      (colimit_ι_comp F N n hn x) hpoint
    rw [hreplace, basedPiMap_comp (q + 1) f g y (f y) (colimit.ι F N x) rfl hpoint hpoint]
    change basedPiMap (q + 1) g (f y) (colimit.ι F N x) hpoint
      (Submission.Lib.HS304HomotopyMaps.inducedMapHom q y f c) = 1
    rw [hzero n y c]
    exact basedPiMap_map_one q g (f y) (colimit.ι F N x) hpoint
  exact ⟨fun a b => (htrivial a).trans (htrivial b).symm⟩

lemma sequential_homotopy_stabilization (r : ℕ)
    (hT1 : ∀ k : ℕ, T1Space (F.obj k))
    (hemb : ∀ k : ℕ, IsClosedEmbedding (F.map (homOfLE (Nat.le_succ k))).hom)
    (hSC : ∀ k : ℕ, SimplyConnectedSpace (F.obj k))
    (hlow : ∀ (k : ℕ) (x : F.obj k) (i : ℕ), i ≤ r → Function.Bijective
      (Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x
        (F.map (homOfLE (Nat.le_succ k))).hom))
    (hhigh : ∀ (k : ℕ) (x : F.obj k) (i : ℕ), r < i →
      ∀ a : HomotopyGroup.Pi (i + 2) (F.obj k) x,
      Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x
        (F.map (homOfLE (Nat.le_succ k))).hom a = 1) :
    SimplyConnectedSpace (colimit F : TopCat.{u}) ∧
      (∀ (x : F.obj 0) (i : ℕ), i ≤ r → Function.Bijective
        (Submission.Lib.HS304HomotopyMaps.inducedMapHom (i + 1) x (colimit.ι F 0).hom)) ∧
      (∀ (w : (colimit F : TopCat.{u})) (i : ℕ), r < i →
        Subsingleton (HomotopyGroup.Pi (i + 2) (colimit F : TopCat.{u}) w)) := by
  have (n : ℕ) : T1Space (F.obj n) := hT1 n
  have (n : ℕ) : SimplyConnectedSpace (F.obj n) := hSC n
  have hF := closedEmbedding_maps_of_step F hemb
  refine ⟨colimit_simplyConnectedSpace F hF, ?_, ?_⟩
  · intro x i hi
    have hstage := pi_bijective_maps_of_step F (i + 1) (fun k x => hlow k x i hi) 0
    exact ⟨colimit_pi_injective F hF (i + 2) 0 x (fun n hn => (hstage n hn x).1),
      colimit_pi_surjective F hF (i + 2) 0 x (fun n hn => (hstage n hn x).2)⟩
  · intro w i hi
    exact colimit_pi_subsingleton_of_step_zero F hF (i + 1) (fun n x a => hhigh n x i hi a) w

end Submission.Obl.hs304_sequential_colimit_homotopy_stabilization
