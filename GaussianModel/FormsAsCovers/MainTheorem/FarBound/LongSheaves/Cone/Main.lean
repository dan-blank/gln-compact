import GaussianModel.FormsAsCovers.MainTheorem.FarBound.LongSheaves.Cone.CodedWords

set_option backward.isDefEq.respectTransparency false

noncomputable section
namespace FormsAsCovers.Summit.Far.Wide
open CategoryTheory RamanujanBound Transport QuaternionForms GaussianFoundations GaussianFoundations.Laurent Finset _root_.FormsAsCovers.Summit.Far.Line Subquotient₃
open GaussianFoundations.TestsBoundedBy (even)
open _root_.FormsAsCovers.Summit.Diagonal.Pairing
open Grand.Limit (Divisors)
open Grand.Variety (Consts Serves)
open FormsAsCovers.Bound.Flat (Values)
open GenericFibreTheory.Rational (Spaces)
open Lift (huge lean)
open scoped NNReal

variable {K Ψ P P' α ι : Type} [OpField K] [OpField Ψ] [Consts K Ψ] [Serves K Ψ] [Divisors P] [Divisors P'] [Nonempty P] [Fintype ι] [DecidableEq ι] {d d' n i j k k' w : ℕ} [NeZero d']
  {X : Summit.Model P d} {X' : Summit.Model P' d'} {H : (Summit.convex P).Convex} {H' : (Summit.convex P').Convex} [Fintype α] [DecidableEq α] {Λ₀ Λ Λ' : Degrees K Ψ} {g A A₁ A₂ : Deg H}
  {S : Diagonal.Pairing X'} {list : Option α → Terms X X'} {U : P' → ℝ} {t : ℝ} {π : Lined ι X X'} {δ₀ : π.link.Lowering S Λ₀} (s : Script list δ₀ n (t • g) U) (fl : Subquotient₃.Flow X Λ t)
  {E : Diagonal.Base X'} {c : (P' → ℝ) → ℝ → E.cone} {𝓢 : S.Scene c} [Algebra ℚ 𝓢.R] [BigLength 𝓢.R] (Y : Block α → Submodule 𝓢.R 𝓢.N) (Z' : Submodule 𝓢.R 𝓢.N) (p : S.Rule) (e : ℝ≥0)
  {ε δ m η G : ℝ≥0} (z : Sizes d d' (Fintype.card ι))

structure IsMeasured (M : Sheet 𝓢.T.A X H (valuesOf 𝓢)) (row : ℤ → Fin (4 * n + 1)) (a : Deg H) (o : ℤ) (k : ℕ) : Prop where
  blur : IsBlur π.link 𝓢 M ((moveHom even).comp fl.φ.toRingHom) s.b.J (entries s.q ∪ entries p)
  rows : ∀ j ∈ Icc 1 k, ∃ b : Deg H, (j • a).1 ≤ b.1 ∧
    Estimates e 𝓢 ((twists n s.D (t • g) (0, row (o + j)) + 0) ∘ π.link.fst) (Far.kernel 𝓢 p) (Y .main) (Y .sub) Z' (M.row (j • a)) (M.row b)

abbrev radius : ℕ := z.M + 2 * z.N + 2 * d + 2

def cornerTestConstant (k : ℕ) (G : ℝ≥0) : ℝ≥0 := 8 * (rayRowConstant d + 1) * (13 + 6 * (2 * radius z + d + 4 : ℕ)) + 12 * k + 5 * G + 31

theorem exists_undoes (count : (entries s.q ∪ entries p).Countable) : ∃ θ : X.self.Cˣ, ∀ x ∈ entries s.q ∪ entries p, SemiconjBy (cst S π.link θ) (moveHom s.b.J x) x :=
  have poly (p : S.Rule) : ∀ a ∈ entries p, ∃ D, a ∈ S.poly D D := let ⟨D, _, x, y, z⟩ := p.deg
    Set.forall_mem_insert.2 ⟨⟨D, AddSubmonoid.subset_closure ⟨_, x, _, y, p.val_den.symm⟩⟩, fun _ m => ⟨D, z m⟩⟩
  δ₀.toDescent.exists_undo s.b.J count fun a m => Or.elim m (poly s.q a) (poly p a)

theorem share_pos : 0 < share s := NNReal.coe_pos.1 ((inv_pos.2 s.b.sum_pos).trans_eq s.b.rank.symm)

variable {s fl Y Z' p e z} {u : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ₀.sec c, s * x ∈ Λ.sec d} {u' : ∀ c, ∃ (d : ℕ) (s : Ψˣ), ∀ x ∈ Λ.sec c, s * x ∈ Λ'.sec d} {γ : X.k →ₒ K}
  {φ : Ψ →+* Module.End 𝓢.R 𝓢.N} {χ : Ψ →+* Module.End (valuesOf 𝓢).R (Block α → 𝓢.N)} {V V₁ V₂ : Widths Ψ} {Y' Z : Submodule 𝓢.R 𝓢.N} (x : Piece ε s fl u u' φ χ V V₁ V₂ Y Y' Z')
  {ρ : Ray n (centred n g) g (s.frame u fl u')} {f : Line.Product ι X X'} {L : Levels f.lines H H'} {D₁ D₂ : Lift.Support (X'.self.all.rich H')} {M₀ M : Sheet 𝓢.T.A X H (valuesOf 𝓢)}

local notation "𝐅" => Script.frame s u fl u'
local notation "𝐲" => Subquotient₃.formula (𝒱 := valuesOf 𝓢) (Script.onRows s 𝓢 0 none) fun a => Script.onRows s 𝓢 1 (some a)
local notation "𝐦" => RingHom.comp χ (moveHom (evenMap even))

theorem fault_le (a : ε ≤ δ) (b : share s * e ≤ δ) : fault s (ε + ε) e k ≤ 2 * (13 + 6 * k) * δ := by
  rw [fault]; grw [a, b.trans (le_self_add (b := δ))]; exact le_of_eq (by ring)

theorem core_le {deg : Fin (4 * n + 1) → Deg H} (F : Λ.Frame fun v w => sectionsOfDegree X H (deg w - deg v)) : (core F).ring ≤ F.ring :=
  Subring.closure_le.2 (Set.union_subset (Set.range_subset_iff.2 F.const) fun _ ⟨_, _, _, m, e⟩ => e ▸ F.mem m)

theorem IsNear.mono {W T T'} (h : Wide.IsNear ε s Y Y' Z' W T) (l : T' ≤ T) : Wide.IsNear ε s Y Y' Z' W T' := { h with
  finite := ne_top_of_le_ne_top h.finite (Gauge.mono_left _ l)
  steady := (Gauge.mono_left _ l).trans h.steady
  dead := (Gauge.mono_left _ (inf_le_inf_right _ l)).trans h.dead }

variable (γ Z p e ρ A A₁ A₂) in
structure Piece.IsReady (x : Piece ε s fl u u' φ χ V V₁ V₂ Y Y' Z') : Prop where
  real : s.IsTrue γ
  same : 𝓢.G = Words.length (valuesOf 𝓢)
  plain : ArePlain (ε + ε) 𝓢 s Y Y' Z'
  rel (a : α) : Y (.rel a) = Z
  finds : s.Finds 𝓢 p (Y .main) Z e
  scalars (k : ℕ) : ∀ y ∈ V.of k, ∃ z ∈ Subring.center X.self.Fn, IsScalar s fl u u' φ z y
  wide : Widens A V ρ
  narrow : Widens 0 V₁ ρ
  low : Widens A₁ V₁ ρ
  top : Widens A₂ V₂ ρ

namespace Piece.IsReady
variable {x} (h : x.IsReady (γ := γ) (Z := Z) (p := p) (e := e) (ρ := ρ) (A := A) (A₁ := A₁) (A₂ := A₂))
include h

theorem isFormula : IsFormula x.wide 𝐲 (core h.wide.frame) 𝐦 :=
  h.wide.isFormula x.acts h.real (fun _ => x.each _) h.scalars (x.steady.wide.isWord (x.moves h.wide.frame.isRing)) x.sends

theorem narrows {B W g'} (k : Widens B W ρ) (eq : g + A = L.fits.mid L.h) (eq' : g + B = g') (le : B.1 ≤ A.1) :
    Narrows (𝒱 := valuesOf 𝓢) (coreRay h.wide.ray eq) 𝐦 𝐲 (coreRay k.ray eq') := h.wide.narrows k x.acts h.real (fun _ => x.each _) h.scalars eq eq' le

theorem near {B} (k : Widens B V₁ ρ) : Wide.IsNear (ε + ε) s Y Y' Z' x.wide (Far.times (φ.comp (moveHom (evenMap even))) (core k.frame).ring (Y .main)) :=
  (x.isNear h.wide h.same).mono (Far.times_mono (core_le _) le_rfl)

end Piece.IsReady
end FormsAsCovers.Summit.Far.Wide
