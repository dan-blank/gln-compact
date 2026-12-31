import AnabelianGeometry.ProPGrothendieckConjecture.FourPuncturedLine.Defs
import AnabelianGeometry.ProPGrothendieckConjecture.AbsoluteGenusZero.CoveringCorrespondences.ConstantAutomorphismStatements
import AnabelianGeometry.ProPGrothendieckConjecture.MeasureValuedCocycles.Statements.TestFunctions

noncomputable section
namespace ProPGrothendieck.FourPuncturedLine
open IntermediateField
open Multiplicative NumberField Filter Module ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.CuspidalExtension
open scoped Pointwise commutatorElement
structure MovingFourthPointWithInvolution {p : ℕ} [Fact p.Prime] {B : Type} [Group B] [TopologicalSpace B] (χ : B →* ℤ_[p]ˣ) where
  (P E Q D : Type)
  [p1 : Group P] [p2 : TopologicalSpace P] [p3 : Pf P] [e1 : Group E] [e2 : TopologicalSpace E] [e3 : Pf E] [q1 : Group Q] [q2 : TopologicalSpace Q] [q3 : Pf Q] [d1 : Group D] [d2 : TopologicalSpace D] [d3 : Pf D]
  M : Mx χ 0 3 P E
  A : AddedCusp M (MonoidHom.id E) Q D
  Φ : FreePair₂ p P
  xy : Φ.x = M.S.c 0 ∧ Φ.y = M.S.c 1
  fix : ∀ d i, ∃ q, d * A.N.j (A.N.S.c i (ofAdd 1)) * d⁻¹ = A.N.j (q * A.N.S.c i (ofAdd (χ (M.π (A.N.π d)) : ℤ_[p])) * q⁻¹)
  io : Q ≃ₜ* Q
  sw : ∀ i, IsConj (A.N.S.c (i + 2) (ofAdd 1)) (io (A.N.S.c i (ofAdd 1)))
  cm : ∀ d, ∃ d', A.N.π d' = A.N.π d ∧ ∀ q q', A.N.j q' = d * A.N.j q * d⁻¹ → A.N.j (io q') = d' * A.N.j (io q) * d'⁻¹
attribute [instance] MovingFourthPointWithInvolution.p1 MovingFourthPointWithInvolution.p2 MovingFourthPointWithInvolution.p3 MovingFourthPointWithInvolution.e1 MovingFourthPointWithInvolution.e2 MovingFourthPointWithInvolution.e3 MovingFourthPointWithInvolution.q1 MovingFourthPointWithInvolution.q2 MovingFourthPointWithInvolution.q3 MovingFourthPointWithInvolution.d1 MovingFourthPointWithInvolution.d2 MovingFourthPointWithInvolution.d3
section
variable {p : ℕ} [Fact p.Prime] {Ω : Type} [Field Ω] [Algebra ℚ Ω] {t : Ω} (X : MovingFourthPointWithInvolution (cy p ℚ (algebraicClosure ℚ Ω))) (j : (Ω ≃ₐ[ℚ⟮t⟯] Ω) →* X.E)
def cu {F : Type} [Field F] (u x : F) : Fin 4 → F := ![u, u - 1, u⁻¹, u - x]
def IsFibreQuotientMap (V : ValuationSubring Ω) (e : V →+* PadicAlgCl p) {F : Type} [Field F] [Algebra (PadicAlgCl p) F] (u x : F) (h : Ge (PadicAlgCl p)⟮u⟯ →* X.Q) : Prop := Continuous h ∧ Function.Surjective h ∧
  h.ker = MaxProPUnramifiedKernel _ {W | ∃ i, ∃ z : (PadicAlgCl p)⟮u⟯, z.1 = cu u x i ∧ W.valuation z < 1} p ∧
  (∀ i W, IsPlaceTrivialOnConstants (PadicAlgCl p) W → W.valuation (cu u x i) < 1 → ∃ q, h '' {s | ∀ z ∈ W, s.1 z ∈ W} = Set.range fun a => q * X.A.N.S.c i a * q⁻¹) ∧
  ∀ a : AbsoluteGenusZero.N.ConstantPreservingAutomorphisms (PadicAlgCl p) F, (a.1.2 = 1 → a.1.1 u = x / u → ∃ q, AbsoluteGenusZero.N.CarriesFunctionTo a.1.1 (fun s => q * X.io (h s) * q⁻¹) h) ∧
    ∀ γ, a.1.1 u = u → (∀ y : V, ∃ m : γ y ∈ V, e ⟨_, m⟩ = a.1.2 (e y)) → ∃ d, X.A.N.π d = j γ ∧ AbsoluteGenusZero.N.CarriesFunctionTo a.1.1 (fun s => d * X.A.N.j (h s) * d⁻¹) (X.A.N.j ∘ h)
def ArisesFromFunctionField : Prop := Continuous j ∧ Function.Surjective j ∧ j.ker = ThricePuncturedProPKernel p t ∧ (∀ γ z, (X.M.π (j γ) z).1 = γ z.1) ∧
  (∀ (i : Fin 3) W, IsPlaceTrivialOnConstants ℚ W → W.valuation (cu t 0 i.castSucc) < 1 → ∃ q, j '' {s | ∀ z ∈ W, W.valuation (s z - z) < 1} = Set.range fun a => X.M.j (q * X.M.S.c i a * q⁻¹)) ∧
  (∀ (w : Ideal (𝓞 (algebraicClosure ℚ Ω))) e, w.IsMaximal → (p : 𝓞 _) ∉ w → X.M.π e ∈ w.inertia _ → ∃ d n, ∀ q, X.A.N.π d = e * X.M.j n ∧ Commute d (X.A.N.j q) ∧ ∀ n', Commute (e * X.M.j n) (X.M.j n')) ∧
  ∀ (V : ValuationSubring Ω) (e : V →+* PadicAlgCl p) (m : t ∈ V) (F : Type) [Field F] [Algebra (PadicAlgCl p) F] [IsAlgClosed F] (u : F), (∀ y, e y = 0 ↔ V.valuation y < 1) → e ⟨t, m⟩ ≠ 0 → e ⟨t, m⟩ ≠ 1 →
    Cv (PadicAlgCl p)⟮u⟯ ∅ → ∃ h, IsFibreQuotientMap X j V e u (algebraMap _ F (e ⟨t, m⟩)) h
end
variable (p : ℕ) [Fact p.Prime]
end ProPGrothendieck.FourPuncturedLine
