import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.FreeVariation
import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.Blocks

noncomputable section

namespace ArtinSoluble.G.Can.BundledLayer
open R Charts Setting Matrix Filter
open TwistRankBound (Sp)
attribute [local irreducible] Ctx.coef deg

variable {p : ℕ} [hp : Fact p.Prime] {D : Setting p} {C : Ctx D} {Q : Finset D.Probe} {χ : C.UnitValuedFunctions} {M B L : BundledLayer D}
  {ι κ μ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] [DecidableEq μ]

variable (χ) in
structure BasePair (g : Pair Q C.Ω) : Prop extends SkewPair id (rk D D.K) g where
  poly : ∀ t, pminor (g t) = groundTwistPolynomial C χ Q t

variable (L) in
def Large (n : ℕ) : Prop := enough (rk D L.U) ≤ n ∧ 2 ^ Fintype.card L.Gal * (2 * Fintype.card L.Gal + 2) ≤ n

variable (C) in
theorem eventually_full_of_splits (h : L.Splits Q) :
    ∀ᶠ χ in big C, Full id (rk D D.K) (C.P D.K C.red χ fun q : Q => q.1.w).uncurry :=
  (eventually_full C h.linesK fun q => ⟨_, q.2, Place.mem_prime_self _ _⟩).mono fun _ => And.left

variable (C) in
theorem eventually_base (h : L.Splits Q) (en : enough (rk D D.K) ≤ Q.card) : ∀ᶠ χ in big C,
    (∃ g : Pair Q C.Ω, BasePair χ g) ∧ ∀ g : Pair Q C.Ω, BasePair χ g → (∀ t, IsBase (g t)) ∧
      ∀ g', polys g' = polys g → (diff g').rank ≤ rk D D.K → Equivalent g' g := by
  filter_upwards [eventually_full_of_splits C h, eventually_up C h] with χ full u
  obtain ⟨G, U, hU, sk, gen, sp, hG⟩ := exists_skewPair h.linesK ⟨u.nice.twist, u.nice.reg, fun _ => u.nice.through _⟩
    u.nice.anti full (by simpa using en)
  refine ⟨⟨G, sk, hG⟩, fun g hg => ?_⟩
  have e : polys g = polys G := funext fun x => by simp only [polys, hg.poly, hG]
  refine ⟨fun t => ⟨hg.skew t, fun a a' b b' ha hb => ?_⟩,
    fun g' k r => gen.unique (by rw [k, e]; exact .refl _) r hg.rank k.symm⟩
  obtain ⟨s, d, hd, rfl⟩ := exists_act (gen.unique (.refl _) sk.rank hg.rank e)
  obtain ⟨S, hS⟩ := Sp.of_spec sp
  have k {a a' b b'} (ha : a ≠ a') (hb : b ≠ b') : ((G t).submatrix ![a, a'] ![b, b']).det ≠ 0 :=
    (Sp.M.submatrix (G := G t) (G' := U t) (fun i j => hS (t, i, j)) _ _).det.ne_zero
      (by rw [det_fin_two]; exact sub_ne_zero.2 (hU.minor_ne (fun _ => rfl) t ha hb))
  have := det_act hd (k ha hb) (k hb ha) s
  rw [det_fin_two] at this
  exact sub_ne_zero.1 this

variable (χ L) in
def Sol (g : Pair Q C.Ω) (G : Pair (Q × L.Gal) C.Ω) : Prop := ∀ t, RigidityCriterion (g t) (G t) ∧ pminor (G t) = L.poly Q χ t

variable (χ M) in
structure Final (g : Pair Q C.Ω) (G : Pair (Q × M.Gal) C.Ω) : Prop where
  sol : Sol χ M g G
  rank : (diff G).rank ≤ rk D M.U
  inv : ∀ t k q q' x y, G t (q, k * x) (q', k * y) = G t (q, x) (q', y)
  skew : ∀ t, IsSkew (Prod.map id M.cGal) (G t)
  push : ∀ (B : BundledLayer D) (le : M.U ≤ B.U), ∃ G₁, Sol χ B g G₁ ∧ ∀ t, Pushes (Prod.map id (res le)) (G t) (G₁ t)
  uniq : ∀ g', polys g' = polys g → (diff g').rank ≤ rk D D.K → Equivalent g' g

end ArtinSoluble.G.Can.BundledLayer
