import Submission.Lib.GridBridgeMovies.StationaryScores
import Submission.Lib.GridBridgeMovies.HeightSampling

namespace Submission.Lib.GridBridgeMovies.Bands

open Function Set Equiv Submission.Lib.GridMoveCalculus Submission.Lib.RectangularDiagrams
open Fold

variable {B C R : Type*} {N : ℕ+} (D : Incidence C R)

private def unband : BandAxis B C 0 ≃ B where
  toFun
    | .inl b => b
    | .inr (j,_) => Fin.elim0 j
  invFun := Sum.inl
  left_inv := by rintro (b | ⟨j,m⟩); rfl; exact Fin.elim0 j
  right_inv _ := rfl

private theorem grid_unband (c : C ≃ Fin N.val) (r : R ≃ Fin N.val) :
    (diagram D 0).grid (unband.trans c) (unband.trans r) = D.grid c r := rfl

/-- A constant-height drawing can be folded into arbitrarily many sample
bands using only elementary grid moves. -/
theorem stationary_fold (c : C ≃ Fin N.val) (r : R ≃ Fin N.val)
    {x : C → ℝ} {y : R → ℝ} (cx : Refines x c) (ry : Refines y r) (k : ℕ) :
    ∃ (P : ℕ+) (cr : BandAxis C C k ≃ Fin P.val) (rr : BandAxis R C k ≃ Fin P.val),
      Refines (stationaryX x k) cr ∧ Refines (stationaryY D y k) rr ∧
      Relation.EqvGen Move (D.grid c r) ((diagram D k).grid cr rr) := by
  classical
  let : Fintype C := Fintype.ofEquiv _ c.symm
  let : Nonempty C := ⟨c.symm ⟨0,N.property⟩⟩
  induction k with
  | zero =>
    refine ⟨N,unband.trans c,unband.trans r,?_,?_,(grid_unband D c r ▸ .refl _)⟩
    · rintro (a|⟨i,m⟩) (b|⟨j,l⟩) hab
      exacts [cx a b ((key_lt_even (by decide : Even 0)).mp hab),Fin.elim0 j,Fin.elim0 i,Fin.elim0 i]
    · rintro (a|⟨i,m⟩) (b|⟨j,l⟩) hab
      exacts [ry a b ((key_lt_even (by decide : Even 0)).mp hab),Fin.elim0 j,Fin.elim0 i,Fin.elim0 i]
  | succ k ih =>
    obtain ⟨P,oc,orr,hoc,hor,walk⟩ := ih
    let A := BandAxis C C (k+1)
    let : Nonempty A := ⟨.inl (Classical.choice ‹Nonempty C›)⟩
    let Q : ℕ+ := ⟨Fintype.card A,Fintype.card_pos⟩
    let base : A ≃ Fin Q.val := Fintype.equivFin _
    let E := diagram D (k+1)
    let rb := E.x.symm.trans base
    obtain ⟨tc,htc⟩ := exists_refinement base (tempX D oc orr)
    obtain ⟨tr,htr⟩ := exists_refinement rb (tempY D orr)
    obtain ⟨fc,hfc⟩ := exists_refinement base (finalX oc x)
    obtain ⟨fr,hfr⟩ := exists_refinement rb (finalY D orr)
    obtain ⟨U,split,position⟩ := place D oc orr
    have eq : U = E.grid tc tr := placed_unique position
      (placed_ranked E tc tr (tempX_inj D oc orr) (tempY_inj D orr) htc htr)
    refine ⟨Q,fc,fr,fun a b h => hfc _ _ (finalX_order oc x hoc a b h),
      fun a b h => hfr _ _ (finalY_order D orr y hor a b h),?_⟩
    exact .trans _ _ _ walk (.trans _ _ _ (eq ▸ split)
      (.trans _ _ _ (rows D oc orr htc htr hfr) (reorder_added D oc orr x htc hfc hfr)))

variable {T : Type*} [TopologicalSpace T] {p : Tracks T C}

/-- At this time every track stands at its assigned grid mark for the full
range of sample heights. -/
def StationaryAt (p : Tracks T C) (t : T) (x : C → ℝ) (y : R → ℝ) : Prop :=
  ∀ z ∈ Icc (0:ℝ) 1, ∀ m, p t z m = (x m.1,y (owner D m))

omit [TopologicalSpace T] in
private theorem scores_at {t : T} {x : C → ℝ} {y : R → ℝ} (ht : StationaryAt D p t x y)
    {k : ℕ} (z : Fin k → ℝ) (hz : ∀ j, z j ∈ Ioo (0:ℝ) 1) :
    xScore (sampleX p z t) = stationaryX x k ∧
      yScore D (sampleY p z t) = stationaryY D y k := by
  have h0 := ht 0 ⟨le_rfl,zero_le_one⟩
  have h1 := ht 1 ⟨zero_le_one,le_rfl⟩
  have hmid (j) := ht (z j) ⟨(hz j).1.le,(hz j).2.le⟩
  constructor
  · funext a
    rcases a with c | ⟨j,m⟩ <;> simp [xScore,sampleX,stationaryX,h0,hmid]
  · funext a
    rcases a with r | ⟨j,m⟩ <;> simp [yScore,sampleY,stationaryY,h1,hmid,top_owner]

theorem Bridge.moves [CompactSpace T] [PreconnectedSpace T] (h : Bridge D p)
    {S : ℕ+} (c : C ≃ Fin N.val) (r : R ≃ Fin N.val) (d : C ≃ Fin S.val) (s : R ≃ Fin S.val)
    {x u : C → ℝ} {y v : R → ℝ} (hc : Refines x c) (hr : Refines y r)
    (hd : Refines u d) (hs : Refines v s) {a b : T}
    (ha : StationaryAt D p a x y) (hb : StationaryAt D p b u v) :
    Relation.EqvGen Move (D.grid c r) (D.grid d s) := by
  classical
  let : Fintype C := Fintype.ofEquiv _ c.symm
  let : Fintype R := Fintype.ofEquiv _ r.symm
  obtain ⟨k,z,hz,reg⟩ := h.sampling D
  obtain ⟨P,ca,ra,hca,hra,start⟩ := stationary_fold D c r hc hr (k+1)
  obtain ⟨Q,cb,rb,hcb,hrb,finish⟩ := stationary_fold D d s hd hs (k+1)
  have eq : P = Q := by simpa using Fintype.card_congr (ca.symm.trans cb)
  subst Q
  obtain ⟨ax,ay⟩ := scores_at D ha z hz
  obtain ⟨bx,by'⟩ := scores_at D hb z hz
  apply Relation.EqvGen.trans _ _ _ start
  apply Relation.EqvGen.trans _ _ _ _ (.symm _ _ finish)
  apply moves_of_bands D (x := sampleX p z) (y := sampleY p z) _ _ reg (ax ▸ hca) (bx ▸ hcb) (ay ▸ hra) (by' ▸ hrb)
  · intro i m
    induction i using Fin.cases with
    | zero => exact ((h.cont m).fst.comp (continuous_id.prodMk continuous_const))
    | succ j => simpa only [sampleX,Fin.cons_succ,Function.comp_def,id_eq] using ((h.cont m).fst.comp (continuous_id.prodMk (continuous_const (y := z j))))
  · intro i m
    induction i using Fin.lastCases with
    | last => simpa only [sampleY,Fin.snoc_last,Function.comp_def,id_eq] using ((h.cont m).snd.comp (continuous_id.prodMk (continuous_const (y := (1:ℝ)))))
    | cast j => simpa only [sampleY,Fin.snoc_castSucc,Function.comp_def,id_eq] using ((h.cont m).snd.comp (continuous_id.prodMk (continuous_const (y := z j))))

end Submission.Lib.GridBridgeMovies.Bands
