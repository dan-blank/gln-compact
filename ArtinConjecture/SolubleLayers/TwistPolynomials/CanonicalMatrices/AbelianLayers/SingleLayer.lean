import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.Characters
import ArtinConjecture.SolubleLayers.TwistPolynomials.CanonicalMatrices.AbelianLayers.Permutation
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.ReducedPolynomials
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.TwistedPoints
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.DualNumbers
import ArtinConjecture.SolubleLayers.TwistPolynomials.GroundField.UnitMeasures
import ArtinConjecture.SolubleLayers.TwistPolynomials.RankBound.Separation
import ArtinConjecture.SolubleLayers.TwistPolynomials.RealTwists.Families
import ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.GroupRing
import ArtinConjecture.SolubleLayers.FittingIdeals.BasicData.GaussRingEmbedding
import ArtinConjecture.SolubleLayers.TwistPolynomials.Descent.AbelianExtensions
import ArtinConjecture.SolubleLayers.TwistPolynomials.LayerInduction.InductiveStep
noncomputable section
namespace ArtinSoluble.G.Can.Exp
open R Ctx Charts Filter
variable {p : ℕ} [Fact p.Prime] {D : Setting p} {C : Ctx D} {L : D.Layer} {χ χ₀ : C.UnitValuedFunctions} {M M' : LimitField p}
  {N : Subgroup L.Gal} {Q : Finset D.Probe} {ι κ κ' : Type}

theorem Fix.prime_iff (f : Fix M N) (ab : L.Abelian) (hQ : L.Splits Q) (q q' : Q) (g g' : D.GK) :
    g'.1 • q'.1.w ∈ (g.1 • q.1.w).prime M ↔ q = q' ∧ (L.toGal g)⁻¹ * L.toGal g' ∈ N := by
  rw [ab.mul_comm]
  constructor
  · rintro ⟨m, hm, e⟩
    let k : D.GK := g'⁻¹ * (⟨m, f.le hm⟩ * g)
    have hk : k.1 • q.1.w = q'.1.w := by simp [k, mul_smul, e]
    obtain rfl : q = q' := Subtype.ext (hQ.distinct q q.2 q' q'.2 ⟨k, k.2, hk⟩)
    have e : L.toGal g' = L.toGal (⟨m, f.le hm⟩ * g) := L.toGal_eq.2 (hQ.split q q.2 ⟨hk, k.2⟩)
    rw [e, map_mul, mul_inv_cancel_right]
    exact ⟨rfl, (f.mem _).1 hm⟩
  · rintro ⟨rfl, h⟩
    exact ⟨_, (f.mem (g' * g⁻¹)).2 h, by simp [mul_smul]⟩

variable (M) in
structure Lists (π : Q × L.Gal → κ) (w : κ → Place p) : Prop where
  le : M ≤ D.K
  ex : ∀ k, ∃ (q : Q) (g : D.GK), π (q, L.toGal g) = k ∧ g.1 • q.1.w = w k
  ker : ∀ (q q' : Q) (g g' : D.GK), g'.1 • q'.1.w ∈ (g.1 • q.1.w).prime M ↔ π (q, L.toGal g) = π (q', L.toGal g')

section
variable {π : Q × L.Gal → κ} {w : κ → Place p} {π' : Q × L.Gal → κ'} {w' : κ' → Place p} (h : Lists M π w)
include h

theorem Lists.mem (k) : w k ∈ Setting.primesUnderProbes Q := let ⟨q, g, _, e⟩ := h.ex k; ⟨q, q.2, g, g.2, e⟩

theorem Lists.iff (q : Q) (g : D.GK) (k) : g.1 • q.1.w ∈ (w k).prime M ↔ k = π (q, L.toGal g) := by
  obtain ⟨q', g', rfl, e⟩ := h.ex k
  rw [← e, h.ker]

theorem Lists.distinct : Distinct M w := fun i j => by
  obtain ⟨q, g, rfl, e⟩ := h.ex j
  exact e ▸ (h.iff q g i).1

theorem Lists.above (h' : Lists M' π' w') (ρ : κ' → κ) (hρ : ∀ z, ρ (π' z) = π z) : Over M M' w w' ρ := by
  refine ⟨h.distinct, h'.distinct, fun a => ?_, ?_⟩
  · obtain ⟨q, g, rfl, e⟩ := h'.ex a
    exact e ▸ (h.iff q g _).2 (hρ _)
  · rintro i _ ⟨m, hm, rfl⟩
    obtain ⟨q, g, -, e⟩ := h.ex i
    rw [← e, ← mul_smul]
    exact ⟨_, (h'.iff q (⟨m, h.le hm⟩ * g) _).2 rfl⟩
end

theorem exists_lists {Δ : Type} [Group Δ] {f : L.Gal →* Δ} (hf : Function.Surjective f) (h : Fix M f.ker) (ab : L.Abelian)
    (hQ : L.Splits Q) : ∃ w, Lists (Q := Q) M (Prod.map id f) w := by
  choose s hs using hf.comp L.toGal_surjective
  exact ⟨fun k => (s k.2).1 • k.1.1.w, h.le, fun k => ⟨k.1, s k.2, Prod.ext rfl (hs _), rfl⟩,
    fun q q' g g' => by rw [h.prime_iff ab hQ]; simp [inv_mul_eq_one]⟩

theorem Fit.artin (h : Fit L χ) (hQ : L.Splits Q) (e) (Δ : Type) [CommGroup Δ] [Fintype Δ] [DecidableEq Δ]
    (f : L.Gal →* Δ) (hf : Function.Surjective f) (le : f.ker ≤ (omG C L).ker) :
    ∃ b : (L.Gal →* C.Oˣ) → Finset (Q × Δ) → C.Ω, (∀ x, b x ∅ = 1) ∧
      (∀ t, ev (layerTwistPolynomial C χ L Q e) (t ∘ Prod.map id f) = 0 ↔ ∃ x, ev (b x) t = 0) ∧
      ∀ x t, ev (b x) (t ∘ Prod.fst) = 0 ↔
        ∃ y : L.Gal →* C.Oˣ, (∀ g ∈ f.ker, y g = x g) ∧ ev (groundTwistPolynomial C (χ * toGlobalCharacter y) Q e) t = 0 := by
  classical
  obtain ⟨M, hM⟩ := exists_fix f.ker
  obtain ⟨w, hw⟩ := exists_lists hf hM h.abelian hQ
  refine ⟨fun x => C.P M C.inc (χ * toGlobalCharacter x) w e, fun x => by simp [Ctx.P, (h.reg_fix hM le x).A_empty],
    fun t => ?_, fun x t => ?_⟩
  · have hL : Lists L.U id fun z : Q × L.Gal => (L.marked z.1 z.2).w :=
      ⟨L.le_K, fun k => ⟨k.1, L.lift k.2, by simp, rfl⟩, fun q q' g g' => by
        rw [fix_U.prime_iff h.abelian hQ]; simp [inv_mul_eq_one]⟩
    simpa using h.zeros hQ hM fix_U bot_le bot_le (.inr (hM.mono fix_Kω le))
      (hw.above hL (Prod.map id f) fun _ => rfl) hw.mem hL.mem 1 e t
  · obtain ⟨w', hω⟩ := exists_lists (M := D.Kω) (QuotientGroup.mk'_surjective (omG C L).ker)
      (by rw [QuotientGroup.ker_mk']; exact fix_Kω) h.abelian hQ
    have hK : Lists (L := L) D.K Prod.fst fun q : Q => q.1.w :=
      ⟨le_rfl, fun q => ⟨q, 1, rfl, one_smul _ _⟩, fun q q' g g' => by rw [fix_K.prime_iff h.abelian hQ]; simp⟩
    refine (h.zeros hQ fix_Kω hM le le (.inr le_rfl) (hω.above hw (Prod.map id (f.liftOfSurjective hf
      ⟨QuotientGroup.mk' (omG C L).ker, by rwa [QuotientGroup.ker_mk']⟩)) (by simp)) hω.mem hw.mem x e (t ∘ Prod.fst)).trans ?_
    simp only [h.zeros hQ fix_K fix_Kω le_top le_rfl (.inl ⟨rfl, rfl⟩) (hK.above hω Prod.fst fun _ => rfl) hK.mem hω.mem]
    exact ⟨fun ⟨y, h1, z, h2, h3⟩ => ⟨z, fun g hg => (h2 g (le hg)).trans (h1 g hg), h3⟩,
      fun ⟨y, h1, h2⟩ => ⟨y, h1, y, fun _ _ => rfl, h2⟩⟩

variable (Q χ) in
abbrev two (η : Bool → C.UnitValuedFunctions) (k : Bool × Bool × Finset Q) : C.O := C.A D.K (χ * η k.1) (fun q : Q => q.1.w) k.2.1 k.2.2

theorem spec_eq {R R' : Type} [CommRing R] [CommRing R'] {x : ι → R} {y : ι → R'} (h : Spec x y) (i j) (e : x i = x j) :
    y i = y j := by simpa [e, sub_eq_zero] using h (.X i - .X j)

variable (L Q χ) in
structure Gen : Prop extends Fit L χ where
  splits : L.Splits Q
  card : enough (rk D D.K) ≤ Fintype.card Q
  base : ∀ H : Bool → Pair Q C.κ, (∀ b, SkewPair id (rk D D.K) (H b)) →
    Spec (fun k => C.red (two χ Q (cond · C.om 1) k)) fun k => polys (H k.1) k.2
  sep : ∀ x : Bool → L.Gal →* C.Oˣ, (∀ b, x b (sg L) = 1) → x false ≠ x true →
    ¬ InC (rk D D.K) (fun e => groundTwistPolynomial C (χ * toGlobalCharacter (x e)) Q e).uncurry ∧
      ∀ e, groundTwistPolynomial C (χ * toGlobalCharacter (x false)) Q e ≠ groundTwistPolynomial C (χ * toGlobalCharacter (x true)) Q e

variable (L Q χ) in
def Has (G : Ker D C.Ω) (t : Bool) (x η : L.Gal →* C.Oˣ) : Prop :=
  pminor (L.block Q (G t L) fun g => C.inc (x g)) = groundTwistPolynomial C (χ * toGlobalCharacter η) Q t

end ArtinSoluble.G.Can.Exp
