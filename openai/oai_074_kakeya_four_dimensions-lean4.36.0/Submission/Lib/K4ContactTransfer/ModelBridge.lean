import Submission.Lib.K4ContactTransfer.PreparedModel

/-! Adapted from: here:o222 (session x0774, branch x0774 of o222). -/

/-! The packaged model has exactly the frozen hypotheses and conclusion. -/

namespace Submission.Lib.K4ContactTransfer

open MeasureTheory Set Filter

theorem GeneralModelPrinciple.toRaw (h : GeneralModelPrinciple) : GeneralPrinciple := by
  intro N K hN hNt hK d kappa ell S U e₀ hd hd1 hk hk1 hl hS hS1 hU he₀
    _regime _horizontal α _ nu mu rho pi b P T n j A B c F
  dsimp only
  intro hcommon hcaps hatlases hnested
  let p : Parameters := ⟨N, K, d, kappa, ell, S, U, e₀⟩
  let a : PreparedModel α := ⟨nu, mu, rho, pi, b, P, T, n, j, A, B, c, F⟩
  apply h p ⟨hN, hNt, hK, hd, hd1, hk, hk1, hl, hS, hS1, hU, he₀⟩ α a
  refine ⟨hcommon, hcaps, ?_, hnested⟩
  intro R hR
  simpa only [PreparedModel.AtlasAt, PreparedModel.fit, PreparedModel.q,
    PreparedModel.width, PreparedModel.narrow, PreparedModel.block, PreparedModel.interval,
    PreparedModel.x, Submission.Lib.K4ContactNormalization.point, a, p,
    Bool.false_eq_true, false_implies, and_true] using hatlases R hR

theorem GeneralPrinciple.toModel (h : GeneralPrinciple) : GeneralModelPrinciple := by
  intro p hp α _ a ha
  rcases hp with ⟨hN, hNt, hK, hd, hd1, hk, hk1, hl, hS, hS1, hU, he₀⟩
  rcases ha with ⟨hcommon, hcaps, hatlases, hnested⟩
  apply h p.N p.K hN hNt hK p.d p.kappa p.ell p.S p.U p.e₀
    hd hd1 hk hk1 hl hS hS1 hU he₀ True.intro (by intro h; cases h)
    α a.nu a.mu a.rho a.pi a.b a.P a.T a.n a.j a.A a.B a.c a.F
    hcommon hcaps ?_ hnested
  intro R hR
  simpa only [PreparedModel.AtlasAt, PreparedModel.fit, PreparedModel.q,
    PreparedModel.width, PreparedModel.narrow, PreparedModel.block, PreparedModel.interval,
    PreparedModel.x, Submission.Lib.K4ContactNormalization.point,
    Bool.false_eq_true, false_implies, and_true] using hatlases R hR

theorem ContactPrinciple.toModel (h : ContactPrinciple) : ContactModelPrinciple := by
  intro p hp α _ a hcontact ha
  rcases hp with ⟨hN, hNt, hK, hd, hd1, hk, hk1, hl, hS, hS1, hU, he₀⟩
  rcases ha with ⟨hcommon, hcaps, hatlases, hnested⟩
  apply h p.N p.K hN hNt hK p.d p.kappa p.ell p.S p.U p.e₀
    hd hd1 hk hk1 hl True.intro hS hS1 hU he₀ True.intro (by intro h; cases h)
    α a.nu a.mu a.rho a.pi a.b a.P a.T a.n a.j a.A a.B a.c a.F
    hcontact hcommon hcaps ?_ hnested
  intro R hR
  simpa only [PreparedModel.AtlasAt, PreparedModel.fit, PreparedModel.q,
    PreparedModel.width, PreparedModel.narrow, PreparedModel.block, PreparedModel.interval,
    PreparedModel.x, Submission.Lib.K4ContactNormalization.point,
    Bool.false_eq_true, false_implies, and_true] using hatlases R hR

theorem ContactModelPrinciple.toRaw (h : ContactModelPrinciple) : ContactPrinciple := by
  intro N K hN hNt hK d kappa ell S U e₀ hd hd1 hk hk1 hl _ hS hS1 hU he₀
    _regime _horizontal α _ nu mu rho pi b P T n j A B c F hcontact
  dsimp only
  intro hcommon hcaps hatlases hnested
  let p : Parameters := ⟨N, K, d, kappa, ell, S, U, e₀⟩
  let a : PreparedModel α := ⟨nu, mu, rho, pi, b, P, T, n, j, A, B, c, F⟩
  apply h p ⟨hN, hNt, hK, hd, hd1, hk, hk1, hl, hS, hS1, hU, he₀⟩ α a hcontact
  refine ⟨hcommon, hcaps, ?_, hnested⟩
  intro R hR
  simpa only [PreparedModel.AtlasAt, PreparedModel.fit, PreparedModel.q,
    PreparedModel.width, PreparedModel.narrow, PreparedModel.block, PreparedModel.interval,
    PreparedModel.x, Submission.Lib.K4ContactNormalization.point, a, p,
    Bool.false_eq_true, false_implies, and_true] using hatlases R hR

theorem generalPrinciple_iff_model : GeneralPrinciple ↔ GeneralModelPrinciple :=
  ⟨GeneralPrinciple.toModel, GeneralModelPrinciple.toRaw⟩

theorem contactPrinciple_iff_model : ContactPrinciple ↔ ContactModelPrinciple :=
  ⟨ContactPrinciple.toModel, ContactModelPrinciple.toRaw⟩

end Submission.Lib.K4ContactTransfer
