import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Comparison.FinerBases.AlmostEveryBase
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.PolesAndLegs
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.Existence
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Terms.DeepBoxModulus
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.Matrices.ConcreteModel.RatioBounds
import GaussianModel.FormsAsCovers.MainTheorem.PiecesTheorem.TautTerms
import GaussianModel.FormsAsCovers.MainTheorem.Boundary.Polarisation.Main

noncomputable section
namespace FormsAsCovers.Summit.Prime.Term
open GaussianFoundations GaussianFoundations.Galois GaussianFoundations.Laurent Grand Grand.Variety Filter Powers Model Model.Over Yoneda
open Main (Given Scene Choices)
open Closed (IsCover)
open FormsAsCovers.Near.Diagonal (Base)
open UltraPower (diag)

theorem mem_deg {P : Type} [Limit.Divisors P] {H : (convex P).Convex} {v : P → ℝ} (c : Limit.IsConvex v) (k : Limit.IsConvex fun p => H.1 p - v p) : v ∈ Deg H :=
  FormsAsCovers.Summit.Model.mem_deg_of_dominates (Tests.Space.polar H).2 (by constructor <;> first | exact k | exact Limit.IsConvex.add H.2 c)

theorem val_mem_deg {P : Type} [Limit.Divisors P] {d n : ℕ} (X : Model P d) (H) (φ : X.E n) : (X.val n · φ) ∈ Deg (P := P) H :=
  mem_deg (X.isConvex (Toric.isPolytope_lin φ)) (Limit.IsConvex.congr (Limit.IsConvex.add H.2 (X.isConvex (Toric.isPolytope_lin (-φ)))) fun _ => by simp [sub_eq_add_neg])

theorem exists_polarisation {P : Type} {d : ℕ} [FormsAsCovers.Graph.Meets d P] {L : Lin} [World L] [Arith L] {F : CoverField L} {W : Counted P} {A : W.Atlas} {H : Marked F W} {𝓣 : F.Two} {S} {B : Base 𝓣 S}
    (h : IsBase H B A) : ∃ K, A.model.IsBig (K : (convex P).Convex) ∧ ∀ v, poles H v ∈ Deg K := by
  obtain ⟨k, mem⟩ := h.units
  have c (j) : Limit.IsConvex fun p => max (W.val p (H.half j)) 0 := 
    (A.model.isConvex (n := k) (IsPolytope.sup (Toric.isPolytope_lin (show A.model.E k from ⟨H.half j, mem j⟩)) .zero)).congr fun _ => rfl
  have e : poles H 1 = fun p => max (W.val p (H.half 0)) 0 + max (W.val p (H.half 1)) 0 := funext (by simp [poles])
  refine ⟨⟨_, (c 0).add (c 1)⟩, ⟨(c 0).add (c 1), fun _ => add_nonneg (le_max_right ..) (le_max_right ..), h.big.trans_eq (congrArg A.model.vol e)⟩, fun v => ?_⟩
  exact Submodule.add_mem _ (Submodule.smul_mem _ v.1 (mem_deg (c 0) ((c 1).congr (by simp)))) (Submodule.smul_mem _ v.2 (mem_deg (c 1) ((c 0).congr (by simp))))

variable {G : Given}

structure Footing (X : Scene G) (A : X.base.counted.Atlas) (𝔽 : CoverField X.L) [IsCover 𝔽] where
  le : 𝔽.field ≤ X.surface.F.field
  {𝓣 : 𝔽.Two} {S : Set (Op 𝔽.lin)}
  B : Base 𝓣 S
  base : IsBase (marked (W := X.base.counted) (X.holds.restrict le 𝓣)) B A
  flows (ρ) : (∀ i, 0 < ρ i) → letI H := (marked (W := X.base.counted) (X.holds.restrict le 𝓣)).flow ρ; IsBase H B A ∧ HasHalves H B A
  C : ℕ → ℕ
  divides (k : ℕ) : 4 ≤ C k ∧ Yoneda.Divides (W := X.base.counted) (X.holds.restrict le 𝓣) A (1 / (k + 1)) (C k)
  fixes (s) : Yoneda.Fixes B s

theorem eventually_based (X : Scene G) {𝔽 : CoverField X.L} [IsCover 𝔽] (le : 𝔽.field ≤ X.surface.F.field) (𝓣 : 𝔽.Two) (𝓜 : 𝔽.Moderate) :
    ∀ᶠ B in FormsAsCovers.Near.Diagonal.large 𝓣, ∀ᶠ A in X.base.counted.aligned, ∃ (F : Footing X A 𝔽) (_ : F.𝓣 = 𝓣) (_ : F.S = B.1), F.B ≍ B.2 := by
  choose C four div using fun k : ℕ => Closed.uniform_divides (W := X.base.counted) (𝓣 := 𝓣) (ε := 1 / (k + 1)) (𝓜 := 𝓜) Nat.one_div_pos_of_nat
  filter_upwards [eventually_countable_forall.2 fun ρ : {ρ : Fin 2 → ℚ // ∀ i, 0 < ρ i} => eventually_hasHalves (scales_flow (W := X.base.counted) (X.holds.restrict le 𝓣) ρ.2),
    Yoneda.eventually_fixes_cover 𝓣] with B halves fixes
  filter_upwards [X.eventually_isBase (ι := Unit) (fun _ => le) fun _ => B.2, X.base.counted.aligned_le
    ((eventually_countable_forall.2 halves).and (eventually_countable_forall.2 fun k => div k (X.holds.restrict le 𝓣)))] with A base k
  exact ⟨⟨le, B.2, (base ()).1, fun ρ p => ⟨(base ()).2 ρ p, k.1 ⟨ρ, p⟩⟩, C, fun i => ⟨four i, k.2 i⟩, fixes⟩, rfl, rfl, .rfl⟩

variable {C : Choices G} {A : C.base.counted.Atlas} (f : A.model.Lower C.top (C.base.pull · ∘ C.place 0)) {𝔽 : CoverField C.L} [IsCover 𝔽] {Q H} (F : C.Frame Q H)

def groundConsts : Op (Far.Const C.L) →ₒ C.top.k := baseConstsEmbedding C.top.self (marked C.holds) f

theorem exists_commonClosureSquare {κ} {E : Products.Lat.Stage F.frame} (S : Settled (groundConsts f) κ E) : letI := S.field
    ∃ i : Op (Far.Const C.L) →ₒ Up (UltraPower (UltraPower S.K late) late), Nonempty (ClosureSquareData i) ∧
      ∀ n, (diag late).comp ((diag late).comp (baseConstsEmbedding (S.Z n).base.flat (marked C.holds) f)) = i := by
  let := S.field
  exact ⟨_, S.large.ultra.ultra.ultra.ultra.ultra.nonempty_closedConstants_of_isLarge, fun n => OpHom.ext fun a =>
    congrArg (diag late <| diag late <| diag late <| diag late <| diag late ·) (DFunLike.congr_fun (S.Z n).eq (groundConsts f a))⟩

variable {f} {Y : C.top.Over} {i : Op (Far.Const C.L) →ₒ Y.flat.C} {home : ClosureSquareData i} (B : Footing C.toScene A 𝔽) (times : (Fin 2 → ℚ) → ℝ × ℝ)

def Footing.Flows (Φ : Floor (Y := Y.flat) H f home 𝔽) : Prop := ∃ ρ pos U Λ dom E line,
  Φ = ⟨B.B, C.holds.restrict B.le B.𝓣, _, (B.flows ρ pos).1, U, Λ, dom, E, rfl, line⟩ ∧ (Φ.guest.s, Φ.guest.t) = times ρ

structure Floor.Steps (Φ : Floor (Y := Y.flat) H f home 𝔽) (n : F.ι) (α β : ℕ) (t : ℚ≥0) where
  Λ : ℝ × ℝ →ₗ[ℝ] Deg H
  slow : (α + 1 : ℝ) • Λ (1, 0) = F.frame.slow.deg n
  fast : (β + 1 : ℝ) • Λ (0, 1) = F.frame.deg (Products.Lat.Dir.fast.by t) n
  same (a b : ℕ) : Λ (a, b) - Φ.baseComparison₃.legs true (a, b) ∈ Ends.principal Y.flat H ∧ Limit.IsConvex (Λ (a, b) - Φ.baseComparison₃.legs true (a, b)).1 ∧
    Limit.IsConvex (Φ.baseComparison₃.legs true (a, b) - Λ (a, b)).1
  flat : Generic.IsPencil Y.flat.flat (Φ.baseComparison₃.deg ((1 : ℚ), 0)) ∧ Generic.IsPencil Y.flat.flat (Φ.baseComparison₃.deg (0, (1 : ℚ)))
  halves : HasHalves Φ.flowed Φ.B A
  low : ∃ K, A.model.IsBig (K : (convex _).Convex) ∧ ∀ v, poles Φ.flowed v ∈ Deg K

end FormsAsCovers.Summit.Prime.Term
