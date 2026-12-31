import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.QuotientPoles
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.OpenUnitPole
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.StrongRank.Cells.SubquotientBrackets
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TestFunctionals.RationalPositionBand

set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent QuaternionForms Grand Grand.Variety Filter Powers FormsAsCovers.Near Model Model.Over Yoneda Robustness.Link.Wide
open Grand.Limit (Divisors)
local notation "Cvx" => Grand.Limit.IsConvex
variable {P : Type} [Divisors P] {d n : ℕ} [NeZero d] {X : Model P d} {Y : X.Over} {H : (convex P).Convex} {o h z W Φ : Deg H} {ω : Windows}

section
variable {M : Y.Mod H} {Z : Products.GradedSubmodules M} {F : Type} [OpField F] [Consts Y.C F] [Serves Y.C F] {Ξ : Exchange Y.C F} {T : NearSectionPair H Ξ} {B : Ground} {A : B.Tame tripleUltrafilter} {N : Sites T A}

theorem isOpen_base {L : Flat fun _ => M} {ν : Deg H → ℕ} (R : ∀ a : Deg H, Cvx a.1 → N.Row L (a + o) (ν a)) : Sites.IsOpen (T.deg 1) R :=
  ⟨T.isConvex zero_le_one, T.nonneg zero_le_one, fun c m a k =>
    let ⟨_, x, y⟩ := Sites.exists_inverse R c m (r := 1) (Sites.joins_one (b := a + T.deg 1) Y k (k.add (T.isConvex zero_le_one)) (le_add_of_nonneg_right (T.nonneg zero_le_one))) (by simp; rfl)
    ⟨(congrArg Mx.rk x).ge.trans (Mx.rk_mul_le_right ..), (congrArg Mx.rk y).ge.trans (Mx.rk_mul_le_left ..)⟩⟩

structure RegularPieceModule (V : Piece N Z ω o h n) (j : Y.C →ₒ B.E) where
  {E : Y.Sheaf H} {L : Flat fun _ => E.M} {ν : Deg H → ℕ}
  R (a : Deg H) : Cvx a.1 → N.Row L (a + o) (ν a)
  π : (Sites.inner R).Map V.inner
  eq : E.M = V.bed
  bed : Sites.IsBaseLattice R
  full (c : B.Cell tripleUltrafilter) (m : ℕ) {a : Deg H} : Cvx a.1 → Mx.rk (V.inner.on c m a a 1) ≤ Mx.rk ((π.app a).map (c.loc m <| A.ι ·))
  regular : (Sites.inner R).genericCone.IsRegular
  based : (Sites.inner R).IsBased j
  off (x : Up F) : Lies B.rowsᶜ (N.Φ (QuaternionForms.move T.free x))
  matrix : ∃ f : E.M ⟶ V.Q, (∀ a, Function.Surjective (f.app a)) ∧ ∀ (a : Deg H) (k : Cvx a.1), ∃ Z, NearSectionPair.IsMatrix f (R a k).1.1 (V.R a k).1.1 Z ∧
    (π.app a).map A.ι = ((V.R a k).U.map (emb _ (Up F)) * Z * (R a k).V.map (emb _ (Up F))).map N.Φ

variable {V : Piece N Z ω o h n} {j : Y.C →ₒ B.E}

variable (V) in
abbrev Piece.window (k : ω.Idx) : Prime.Window Y H d := ⟨ω.stride k • h, (Y.all.of (ω.stride k • h) <| V.x k ·), fun _ => Tests.Filtration.of_mem ..⟩

namespace RegularPieceModule
variable (Λ : RegularPieceModule V j) {𝓑 : ∀ k, Submodule ℚ (X.E k)} {β : ℕ}

abbrev inner := Sites.inner Λ.R

theorem isLean (mono : ∀ k, ∀ φ ∈ 𝓑 k, ∃ x, T.IsMonomial φ x) : Λ.inner.IsLean 𝓑 :=
  have := Λ.E.plain.space; Sites.isLean Λ.R Λ.E.regular Λ.bed.cvx Λ.bed.big Λ.bed.thick Λ.regular Λ.off mono

end RegularPieceModule
end

variable {P₀ : Type} [FormsAsCovers.Graph.Meets 1 P₀] {M : Y.flat.Mod H} {Z : Products.GradedSubmodules M} {L : Lin} [World L] [Arith L] {𝓦 : Counted P₀} {A : 𝓦.Atlas} {pull : (P₀ → ℝ) → P → ℝ}
  {i : Op (Far.Const L) →ₒ Y.flat.C} {f : A.model.Lower X pull} {home : ClosureSquareData i} {F : CoverField L} [Closed.IsCover F] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [CompactSpace G] [T2Space G] {ζ : Zone (Weil L) G} {rows shared : Set Site} {count : (rows ∪ shared).Countable} {apart : Disjoint rows shared} {inf : rows.Infinite} {K : (convex P₀).Convex}

set_option maxHeartbeats 1600000 in
theorem Floor.nonempty_closed_plain_image (Φ : Floor H f home F) (V : Piece (Φ.sites ζ count apart inf) Z ω o h n) (halves : HasHalves Φ.flowed Φ.B A) (wide : A.model.IsBig K)
    (low : ∀ v, poles Φ.flowed v ∈ Deg K) (big : X.IsBig H) (high : Cvx (o - Φ.baseComparison₃.deg 1).1) : Nonempty (RegularPieceModule V ((emb (Bunch Y.flat.C) (Op home.Ω)).comp Bunch.incl)) := by
  obtain ⟨E, _, _, R, π, eq, bed, matrix, full⟩ := V.exists_module_rk_inner_le big (Φ.base.hasPencils Φ.U Φ.Λ Φ.dom) high (Φ.guest.isDeep Φ.Λ ζ count apart _)
    ⟨by simpa [axis] using Φ.base.isPencil Φ.U Φ.Λ Φ.dom Y.flat.flat 0 one_pos, by simpa [axis] using Φ.base.isPencil Φ.U Φ.Λ Φ.dom Y.flat.flat 1 one_pos⟩
  obtain ⟨Γ, -⟩ := Φ.base.exists_plane Φ.dom Φ.U Φ.Λ rfl wide low halves (Φ.sites ζ count apart inf).order
  exact ⟨R, π, eq, bed, full, Sites.isRegular Γ R (Φ.base.clears Φ.U Φ.Λ Φ.dom low) E.regular bed.cvx,
    (congrArg _ (DFunLike.ext _ _ fun _ => Φ.guest.const _)).mp (Host.isBased ..), Host.lies_free _ _, matrix⟩

end Prime.Term

namespace Total
open GaussianFoundations GaussianFoundations.Galois Grand Filter FormsAsCovers.Period FormsAsCovers.Powers FormsAsCovers.Cover.Model Square Total.Core NumberField FormsAsCovers.Summit.Prime FormsAsCovers.Summit.Prime.Yoneda
open GaussianFoundations.Laurent (Op Products)
open FormsAsCovers.Cover.ClassField (sqMap)
open FormsAsCovers.Period.Over (extra)
open scoped Grand.Volume
variable {L : Lin} [World L] [Arith L] {n : ℕ} [HasField n] [NeZero n] [IsPrincipalIdealRing (𝓞 (Fld n))] [FormsAsCovers.Graph.IsGauss (Fld n)] {𝓖 : Grand.Setting L n}
  {𝓗 : Grand.Setting L (FormsAsCovers.Graph.base n)} {S : Surface L n} (T : Total 𝓖 𝓗 S) (full : T.IsFull)

end FormsAsCovers.Summit.Total
