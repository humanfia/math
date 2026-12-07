module

public import Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop.SimplexCube
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.Faces
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.HomotopyExtension
import all Submission.Obl.Hurewicz__finiteFirstGroupThroughSix.SimplexHomeomorphism
import all LeanPool.HopfProblem.HomologyTheory.SingularMayerVietoris

namespace Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
open Mathoverflow1973 FirstHurewicz
open Submission.Obl.Hurewicz__finiteFirstGroupThroughSix
open SecondHurewicz.SimplyConnected HigherHurewicz
open scoped unitInterval

noncomputable section

variable {E Y Z : Type} [TopologicalSpace E] [TopologicalSpace Y] [TopologicalSpace Z]

public def LiftsCubes (p : C(E,Y)) (n : ℕ) : Prop :=
  ∀ (g : C(Bd n,E)) (b : C(Q n,Y)), (∀ u : Bd n, p (g u) = b u.val) →
    ∃ G : C(Q n,E), (∀ u : Bd n, G u.val = g u) ∧ p.comp G = b

private theorem lifts_simplex {p : C(E,Y)} {n : ℕ} (hp : LiftsCubes p n)
    (g : C(SimplexBoundary n,E)) (b : SingularSimplex Y n)
    (h : ∀ u : SimplexBoundary n, p (g u) = b u.val) :
    ∃ G : SingularSimplex E n, (∀ u : SimplexBoundary n, G u.val = g u) ∧ p.comp G = b := by
  let e := simplexCubeHomeomorph n
  let d := e.subtype (fun s ↦ (simplexCubeHomeomorph_boundary_iff n s).symm)
  obtain ⟨G,hG,hpG⟩ := hp (g.comp (ContinuousMap.ofClass d.symm))
    (b.comp (ContinuousMap.ofClass e.symm)) (fun u ↦ h (d.symm u))
  refine ⟨G.comp (ContinuousMap.ofClass e),fun u ↦ ?_,ContinuousMap.ext fun u ↦ ?_⟩
  · exact (hG (d u)).trans (congrArg g (d.symm_apply_apply u))
  · exact (DFunLike.congr_fun hpG (e u)).trans (congrArg b (e.symm_apply_apply u))

variable (r : C(Z,Y)) (i : C(E,Z))

/-- A choice of singular simplex lifts in one degree. The choices fix the
simplices from E and glue on the boundary of every simplex in the next degree. -/
private structure Level (n : ℕ) where
  lift : SingularSimplex Z n → SingularSimplex E n
  projects : ∀ smp, (r.comp i).comp (lift smp) = r.comp smp
  fixed : ∀ τ, lift (i.comp τ) = τ
  compatible : ∀ smp : SingularSimplex Z (n+1),
    FaceCompatible (fun j ↦ (lift (smp.comp (simplexFace n j))).comp ContinuousMap.snd)

private theorem choose_fixed {n : ℕ} (hi : Function.Injective i)
    (P : SingularSimplex Z n → SingularSimplex E n → Prop)
    (existence : ∀ smp, ∃ τ, P smp τ) (fixed : ∀ τ, P (i.comp τ) τ) :
    ∃ l : SingularSimplex Z n → SingularSimplex E n, (∀ smp, P smp (l smp)) ∧
      ∀ τ, l (i.comp τ) = τ := by
  classical
  have h (smp : SingularSimplex Z n) :
      ∃ v, P smp v ∧ ∀ τ, i.comp τ = smp → v = τ := by
    by_cases he : ∃ τ, i.comp τ = smp
    · obtain ⟨t,rfl⟩ := he
      exact ⟨t,fixed t,fun τ ht ↦ ContinuousMap.ext fun x ↦ hi (DFunLike.congr_fun ht.symm x)⟩
    · obtain ⟨t,ht⟩ := existence smp
      exact ⟨t,ht,fun τ ht' ↦ (he ⟨τ,ht'⟩).elim⟩
  exact ⟨fun smp ↦ (h smp).choose,fun smp ↦ (h smp).choose_spec.1,
    fun τ ↦ (h _).choose_spec.2 τ rfl⟩

private def levelZero (e₀ : E) (hi : Function.Injective i) (hp : LiftsCubes (r.comp i) 0) :
    Level r i 0 := by
  have existsLift (smp : SingularSimplex Z 0) : ∃ τ, (r.comp i).comp τ = r.comp smp := by
    have empty (u : SimplexBoundary 0) : False := by
      obtain ⟨j,_⟩ := (simplexCubeHomeomorph_boundary_iff 0 u.val).mpr u.2
      exact j.elim0
    obtain ⟨G,_,hG⟩ := lifts_simplex hp (ContinuousMap.const _ e₀) (r.comp smp)
      (fun u ↦ (empty u).elim)
    exact ⟨G,hG⟩
  let h := choose_fixed i hi (fun smp τ ↦ (r.comp i).comp τ = r.comp smp) existsLift (fun _ ↦ rfl)
  exact ⟨h.choose,h.choose_spec.1,h.choose_spec.2,fun _ ↦ faceCompatible_zero _⟩

private def RespectsFaces {n : ℕ} (l : Level r i n) (l' : Level r i (n+1)) : Prop :=
  ∀ (smp : SingularSimplex Z (n+1)) j,
    (l'.lift smp).comp (simplexFace n j) = l.lift (smp.comp (simplexFace n j))

private theorem levelSucc {n : ℕ} (l : Level r i n) (hi : Function.Injective i)
    (hp : LiftsCubes (r.comp i) (n+1)) :
    ∃ l' : Level r i (n+1), RespectsFaces r i l l' := by
  let P (smp : SingularSimplex Z (n+1)) (τ : SingularSimplex E (n+1)) :=
    (r.comp i).comp τ = r.comp smp ∧ ∀ j,
      τ.comp (simplexFace n j) = l.lift (smp.comp (simplexFace n j))
  have existence (smp : SingularSimplex Z (n+1)) : ∃ τ, P smp τ := by
    let F (j : Fin (n+2)) := (l.lift (smp.comp (simplexFace n j))).comp
      (ContinuousMap.snd : C(I × Simplex n,Simplex n))
    let hF := l.compatible smp
    let g : C(SimplexBoundary (n+1),E) := (glueFaceHomotopies F hF).comp
      ((ContinuousMap.const _ 0).prodMk (ContinuousMap.id _))
    have hg (j) (s) : g (simplexFaceBoundary n j s) = l.lift (smp.comp (simplexFace n j)) s :=
      glueFaceHomotopies_face F hF j 0 s
    have hover (u : SimplexBoundary (n+1)) : (r.comp i) (g u) = r.comp smp u.val := by
      obtain ⟨j,s,rfl⟩ := simplexBoundary_exists_face n u
      rw [hg]
      exact DFunLike.congr_fun (l.projects (smp.comp (simplexFace n j))) s
    obtain ⟨τ,hτ,hpτ⟩ := lifts_simplex hp g (r.comp smp) hover
    exact ⟨τ,hpτ,fun j ↦ ContinuousMap.ext fun s ↦ (hτ (simplexFaceBoundary n j s)).trans (hg j s)⟩
  have fixed (τ : SingularSimplex E (n+1)) : P (i.comp τ) τ :=
    ⟨rfl, fun j ↦ (l.fixed (τ.comp (simplexFace n j))).symm⟩
  obtain ⟨t,ht,hfix⟩ := choose_fixed i hi P existence fixed
  refine ⟨⟨t,fun smp ↦ (ht smp).1,hfix,?_⟩,fun smp ↦ (ht smp).2⟩
  intro smp
  apply faceCompatible_of_cofaceCompatible
  intro a b hab s u
  have h₁ := (ht (smp.comp (simplexFace (n+1) b.succ))).2 a
  have h₂ := (ht (smp.comp (simplexFace (n+1) a.castSucc))).2 b
  rw [PeriodTorusLineBundle.ChernCocycle.singularSimplex_face_face smp hab] at h₁
  exact DFunLike.congr_fun (h₁.trans h₂.symm) u

private def levels (e₀ : E) (hi : Function.Injective i) {k : ℕ}
    (hp : ∀ n, n ≤ k → LiftsCubes (r.comp i) n) : (n : ℕ) → n ≤ k → Level r i n
  | 0, _ => levelZero r i e₀ hi (hp 0 (Nat.zero_le _))
  | n+1, hn => (levelSucc r i (levels e₀ hi hp n (by omega)) hi (hp _ hn)).choose

private theorem levels_faces (e₀ : E) (hi : Function.Injective i) {k : ℕ}
    (hp : ∀ n, n ≤ k → LiftsCubes (r.comp i) n) {n : ℕ} (hn : n+1 ≤ k) :
    RespectsFaces r i (levels r i e₀ hi hp n (by omega)) (levels r i e₀ hi hp (n+1) hn) :=
  (levelSucc r i _ hi (hp _ hn)).choose_spec

end
end Submission.Obl.EilenbergMacLane__projectiveThreeSpaceToLoop
