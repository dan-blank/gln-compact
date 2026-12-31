import AnabelianGeometry.AbsoluteGrothendieckConjecture.NodalDataGaloisAction.Defs

namespace AbsoluteGrothendieck.MarkedExtensionEquivalence
open AbsoluteGrothendieck.ResiduesAndForms.C.Res AbsoluteGrothendieck.MultiplicativeFormalGroupLeaf₂.Gal AbsoluteGrothendieck.FreeProPHodgeTateWeights AbsoluteGrothendieck.SecondMomentDistributions AbsoluteGrothendieck.ProcyclicUniformWeights AbsoluteGrothendieck.CuspedSurfaceGroupWeights AbsoluteGrothendieck.ClassGroupPTorsion AbsoluteGrothendieck.MarkedGraphOfGroups
open AbsoluteGrothendieck.NodalDataConverse (NodalGraphShape Grd)
open AbsoluteGrothendieck.L0 (Qb chi)
open AbsoluteGrothendieck.CrossedProductExtension (Fx)
noncomputable section
variable {p : ℕ} [Fact p.Prime]

section
variable {Γ : Subgroup (padicAbsGaloisGroup p)} {E E' : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  [Group E'] [TopologicalSpace E'] [IsTopologicalGroup E'] {π : E →* Γ} {π' : E' →* Γ} {k k' n : ℕ}
  {G : CuspidalGraphOfGroups π.ker k n} {G' : CuspidalGraphOfGroups π'.ker k' n} {C : Cvs G} {C' : Cvs G'}
def LcS (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p) (h : Fin (G.r + 1) → ℤ_[p]ˣ) (h' : Fin (G'.r + 1) → ℤ_[p]ˣ) : Prop :=
  Legs δ.I ∧ ∀ v : Fin (G.r + 1), ProPCurveIsomorphisms.Semi p σ (δ.ψ v) ∧ h' (δ.I.σ v) = h v ∧
    (∀ (γ : VertexStabiliser₂ G v) (γ' : VertexStabiliser₂ G' (δ.I.σ v)), (π' γ' : padicAbsGaloisGroup p) = σ * π γ * σ⁻¹ → ∀ z : (C v).M,
      δ.ψ v ((C v).a γ z) = (C' (δ.I.σ v)).a γ' (δ.ψ v z)) ∧
    ∀ (b : FlagAtVertex G v) (b' : FlagAtVertex G' (δ.I.σ v)), b'.1 = δ.I.τ b.1 → ∀ z : (C v).M,
      z ∈ ((C v).b b).1 ↔ δ.ψ v z ∈ ((C' (δ.I.σ v)).b b').1
def CarriesThicknessClassesToTwists (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p) (ε : ℕ → Qb p) (h : Fin (G.r + 1) → ℤ_[p]ˣ)
    (h' : Fin (G'.r + 1) → ℤ_[p]ˣ) : Prop :=
  ∀ (v w : Fin (G.r + 1)) (b1 : FlagAtVertex G v) (b2 : FlagAtVertex G w) (t : π.ker) (b1' : FlagAtVertex G' (δ.I.σ v))
    (b2' : FlagAtVertex G' (δ.I.σ w)) (t' : π'.ker) (s1 : (C v).M) (s2 : (C w).M) (θ : E → ℤ_[p]) (θ' : E' → ℤ_[p]),
    Edge G b1.1 b2.1 t → Edge G' b1'.1 b2'.1 t' → b1'.1 = δ.I.τ b1.1 → (C v).Par b1 s1 → (C w).Par b2 s2 →
    IsThicknessCharacter C ε h b1 b2 t s1 s2 θ → IsThicknessCharacter C' ε h' b1' b2' t' (δ.ψ v s1) (δ.ψ w s2) θ' →
    ∃ m : ℤ_[p], ∀ γ ∈ St G b1.1, ∀ γ' ∈ St G' b1'.1, (π' γ' : padicAbsGaloisGroup p) = σ * π γ * σ⁻¹ →
      θ' γ' - chG p σ * θ γ = (chE π γ - 1) * m
def cor (G : CuspidalGraphOfGroups π.ker k n) : Subgroup (padicAbsGaloisGroup p) := (E1 G).map (Γ.subtype.comp π)
def Std (C : Cvs G) (ε : ℕ → Qb p) (h : Fin (G.r + 1) → ℤ_[p]ˣ) (s : ∀ v : Fin (G.r + 1), FlagAtVertex G v → (C v).M)
    (θ : Fin k → padicAbsGaloisGroup p → ℤ_[p]) : Prop := ∀ e : Fin k,
  (C _).Par (⟨Sum.inl (e, true), rfl⟩ : FlagAtVertex G (G.vt e)) (s _ ⟨Sum.inl (e, true), rfl⟩) ∧
  (C _).Par (⟨Sum.inl (e, false), rfl⟩ : FlagAtVertex G (G.vo e)) (s _ ⟨Sum.inl (e, false), rfl⟩) ∧
  IsThicknessCharacter C ε h (⟨Sum.inl (e, true), rfl⟩ : FlagAtVertex G (G.vt e)) (⟨Sum.inl (e, false), rfl⟩ : FlagAtVertex G (G.vo e)) (G.t e)
    (s _ ⟨Sum.inl (e, true), rfl⟩) (s _ ⟨Sum.inl (e, false), rfl⟩) fun γ : E => θ e (π γ)
def IsKummerCocycleOn₂ (B : Subgroup (padicAbsGaloisGroup p)) (ε : ℕ → Qb p) (u : Qb p) (κ : padicAbsGaloisGroup p → ℤ_[p]) : Prop :=
  ∃ ρ : ℕ → Qb p, ρ 0 = u ∧ (∀ m : ℕ, ρ (m + 1) ^ p = ρ m) ∧
    ∀ γ ∈ B, ∀ m : ℕ, γ (ρ m) = ε m ^ (PadicInt.toZModPow m (κ γ)).val * ρ m
def KummerClassesCorrespond (δ : GraphFieldBijection C C') (σ : padicAbsGaloisGroup p) (ε : ℕ → Qb p) (h : Fin (G.r + 1) → ℤ_[p]ˣ)
    (s : ∀ v : Fin (G.r + 1), FlagAtVertex G v → (C v).M) (s' : ∀ v : Fin (G'.r + 1), FlagAtVertex G' v → (C' v).M)
    (θ : Fin k → padicAbsGaloisGroup p → ℤ_[p]) (θ' : Fin k' → padicAbsGaloisGroup p → ℤ_[p]) : Prop :=
  ∃ (u : GraphFlag k n → Qb p) (κ : GraphFlag k n → padicAbsGaloisGroup p → ℤ_[p]),
    (∀ (v : Fin (G.r + 1)) (b : FlagAtVertex G v) (b' : FlagAtVertex G' (δ.I.σ v)), b'.1 = δ.I.τ b.1 →
      (∃ a : Fin k × Bool, b.1 = Sum.inl a) → IsKummerCocycleOn₂ (cor G') ε (u b.1) (κ b.1) ∧
        ((C' (δ.I.σ v)).b b').1.valuation
          (δ.ψ v (s v b) / s' _ b' - algebraMap (Qb p) (C' (δ.I.σ v)).M (u b.1)) < 1) ∧
    ∀ (e : Fin k) (e' : Fin k') (d : Bool), δ.I.τ (Sum.inl (e, true)) = Sum.inl (e', d) → ∃ m : ℤ_[p], ∀ γ ∈ cor G,
      θ' e' (σ * γ * σ⁻¹) + h (G.vt e) * κ (Sum.inl (e, true)) (σ * γ * σ⁻¹) +
        h (G.vo e) * κ (Sum.inl (e, false)) (σ * γ * σ⁻¹) - chG p σ * θ e γ = (chG p γ - 1) * m
end

def graphOfGroupsMap₂ {F F' : Type} [Group F] [Group F'] {k n : ℕ} {S : NodalGraphShape k n} (A : Grd F S) (φ : F ≃* F') : Grd F' S where
  D v := (A.D v).map (φ : F →* F')
  y b := φ (A.y b)
  hy b := ⟨A.y b, A.hy b, rfl⟩
  t e := φ (A.t e)
  α v j := ⟨φ (A.α v j), _, (A.α v j).2, rfl⟩
  β v j := ⟨φ (A.β v j), _, (A.β v j).2, rfl⟩
  z v j := ⟨φ (A.z v j), _, (A.z v j).2, rfl⟩
def Emb {Γ Γ1 : Subgroup (padicAbsGaloisGroup p)} {E0 E : Type} [Group E0] [TopologicalSpace E0] [Group E] [TopologicalSpace E]
    (π0 : E0 →* Γ1) (π : E →* Γ) (J : E0 →* E) : Prop :=
  Continuous π ∧ Function.Surjective π ∧ Topology.IsOpenEmbedding J ∧
    (∀ z : E0, (π (J z) : padicAbsGaloisGroup p) = π0 z) ∧ ∀ e : E, e ∈ J.range ↔ (π e : padicAbsGaloisGroup p) ∈ Γ1

variable (p)
end
end AbsoluteGrothendieck.MarkedExtensionEquivalence
