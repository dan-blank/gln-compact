import AbelianVarieties.PadicPeriodBound.SiegelFamilies.Assembly.FamilyStatements

open Complex Matrix
noncomputable section
namespace MumfordTateTateForms.LG.LevelRing
open Raw
section
variable {K₀ : IntermediateField ℚ ℂ} {n g p l k : ℕ} [Fact p.Prime] [Fact l.Prime] (Φ : Raw K₀ n g)
variable (io : ℂ →+* ℂ_[p])
def Tr (z w : Fin n → ℂ) (γ : Mx g ℤ_[l]) : Prop := z ∈ Φ.T ∧ Φ.Near io z (io ∘ Φ.y w) ∧ Φ.val io z (io ∘ Φ.y w) Φ.a = io (Φ.a w) ∧
  Φ.Sends (Φ.val io z (io ∘ Φ.y w)) (fun F => io (F w)) γ
def Lift (w : Fin n → ℂ) (γ : Mx g ℤ_[l]) (T : Mx g ℂ_[p]) : Prop := ∃ (w' : Fin n → ℂ) (φ : Mx g ℤ) (μ : ℕ) (γ' : Mx g ℤ_[l]),
  ¬l ∣ μ ∧ φᵀ * StandardAlternatingMatrix₂ ℤ g * φ = μ • StandardAlternatingMatrix₂ ℤ g ∧ Hom Φ w w' φ ∧ Tr Φ io w' w γ' ∧ (∀ i, ‖io (Φ.y w i - Φ.y w' i)‖ ≤ ((p : ℝ) ^ 2)⁻¹) ∧
  γ = γ' * φ.map (↑) ∧ T = Jm Φ io w' (io ∘ Φ.y w) * (Φ.per w' * φ.map ((↑) : ℤ → ℂ) * (Φ.per w)⁻¹ : Mx g ℂ).map io
def MT (Ω : Mat ℂ g) (F : Type) [Field F] [Algebra ℚ F] : Set (Mx g F) := {h | h.det ≠ 0 ∧
  ∀ ξ : Mat ℝ (g + g), NormalizedPeriodMatrix Ω * cx ξ = I • NormalizedPeriodMatrix Ω → ∀ f ∈ MumfordTateVanishingIdeal ξ, MvPolynomial.aeval (fun s => h s.1 s.2) f = 0}
def ql (γ : Mx g ℤ_[l]) : Mx g ℚ_[l] := γ.map (↑)
def AllW (D : Cardinal → Prop) (P : ∀ {K₀ n g p} [Fact p.Prime], Raw K₀ n g → Lin n g → ∀ (l : ℕ) [Fact l.Prime], (ℂ ≃+* ℂ_[p]) → (Fin n → ℂ) → Prop) : Prop :=
  ∀ K₀ n g p [Fact p.Prime] (Φ : Raw K₀ n g) Z l [Fact l.Prime] (io : ℂ ≃+* ℂ_[p]) w, Std Φ Z 0 → Φ.Fam l → w ∈ Φ.T → Φ.Good io.toRingHom w →
    FiniteDimensional ℚ_[p] (IntermediateField.adjoin ℚ_[p] (io '' Φ.fld w)) → D (Algebra.trdeg ℚ (Φ.fld w)) → P Φ Z l io w
def Seed : Prop := AllB fun {_ _ g} Φ _ l _ => ∀ k z (e : TensorCoordinates₂ g k ℤ), Alg Φ z → Lef Φ z e →
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ K' ≥ K, FiniteDimensional ℚ K' → Φ.Seeded l K' z e
def Bound (d : ℕ) : Prop := AllW (· = d) fun {_ _ g p _} Φ Z l _ io w => ∀ (u s : ℕ) (γ : Fin u → Mx g ℤ_[l]) (T : Fin u → Mx g ℂ_[p])
  (q : Fin s → Fin u × Fin (g + g) × Fin (g + g)), (∀ a, Lift Φ io.toRingHom w (γ a) (T a)) →
  (∀ f : MvPolynomial (Fin s) ℚ_[l], (∀ h ∈ MT (Z w) ℚ_[l], MvPolynomial.eval (fun t => (h * ql (γ (q t).1) * h⁻¹) (q t).2.1 (q t).2.2) f = 0) → f = 0) →
  (s : Cardinal) ≤ Algebra.trdeg ℚ (IntermediateField.adjoin ℚ (io '' Φ.fld w ∪ {x | ∃ a i j, x = T a i j}))
def ClsStmt : Prop := AllB fun {_ _ g} Φ _ l _ => ∀ k z (e : TensorCoordinates₂ g k ℤ), Alg Φ z → Lef Φ z e →
  ∃ K : IntermediateField ℚ ℂ, FiniteDimensional ℚ K ∧ ∀ K' ≥ K, Φ.Class l K' z e
def DenStmt : Prop := AllB fun {_ n g} Φ _ l _ => ∀ k, ∃ (q : ℕ) (_ : Fact q.Prime) (j : ℂ →+* ℂ_[q]) (y₀ : Fin n → ℂ) (s : ℕ) (y : Fin s → Fin n → ℂ)
  (c : Fin s → TensorCoordinates₂ g k ℤ) (γ : Fin s → Mx g ℤ_[l]), Alg Φ y₀ ∧ Φ.Good j y₀ ∧ (∀ i, Alg Φ (y i) ∧ Lef Φ (y i) (c i) ∧ Tr Φ j (y i) y₀ (γ i)) ∧
  Submodule.span ℚ_[l] (Set.range fun i t => (act (γ i) (c i) t : ℚ_[l])) = ⊤ ∧
  Submodule.span ℂ_[q] (Set.range fun i t => Φ.val j (y i) (j ∘ Φ.y y₀) (Φ.deRhamFormOfTensor (c i) t)) = ⊤
def SeedJoin : Prop := ClsStmt → FrobStmt → DenStmt → Seed
def PowStmt : Prop := AllW (fun _ => True) fun {K₀ n g _ _} Φ _ l _ io w => ∀ r, ∃ (K₁ : IntermediateField ℚ ℂ) (Φ' : Raw K₁ (r * n) (r * g)) (Z' : _) (c : _)
  (ix : Fin r × Fin (g + g) ≃ Fin (r * g + r * g)) (b : Φ'.ι ≃ (Fin r → Φ.ι)), K₀ ≤ K₁ ∧ Std Φ' Z' c ∧ Φ'.Fam l ∧
  (∀ s t, StandardAlternatingMatrix₂ ℤ _ (ix s) (ix t) = if s.1 = t.1 then StandardAlternatingMatrix₂ ℤ g s.2 t.2 else 0) ∧
  (∀ τ ∈ Φ'.T, (∀ a, (fun i => τ (finProdFinEquiv (a, i))) ∈ Φ.T ∧ ∀ i, Φ'.y τ (finProdFinEquiv (a, i)) = Φ.y (fun i => τ (finProdFinEquiv (a, i))) i) ∧
    (∀ s t, Φ'.per τ (ix s) (ix t) = if s.1 = t.1 then Φ.per (fun i => τ (finProdFinEquiv (s.1, i))) s.2 t.2 else 0) ∧
    ∀ i x, Φ'.Ψ i x τ 0 = ∏ a, Φ.Ψ (b i a) (fun s => x (ix (a, s))) (fun i => τ (finProdFinEquiv (a, i))) 0) ∧
  ∀ τ : Fin (r * n) → ℂ, (∀ a, ∃ γ : Mx g ℤ_[l], Tr Φ io.toRingHom (fun i => τ (finProdFinEquiv (a, i))) w γ) → τ ∈ Φ'.T ∧ Φ'.Good io.toRingHom τ
end
section
variable {g : ℕ}
def Lv (l : ℕ) (χ : Mx g ℚ) (ε : Mx g ℤ) : Prop := IsSymplecticMatrix χ ∧ ∃ (a : ℕ) (M : Mx g ℤ), (l ^ a : ℚ) • (χ - zq ε) = zq (32 • M)
def ActQ (χ : Mx g ℚ) (Ω u : Mat ℂ g) : Prop := Sieg Ω ∧ Sieg u ∧ ∃ A : Mat ℂ g, NormalizedPeriodMatrix Ω * χ.map ((↑) : ℚ → ℂ) = A * NormalizedPeriodMatrix u
abbrev M2 (S : Type) := Matrix (Fin 2) (Fin 2) S
def kr {S : Type} [CommRing S] (g : ℕ) (m : M2 S) : Mx g S := AH.blk (scalar _ (m 0 0)) (scalar _ (m 0 1)) (scalar _ (m 1 0)) (scalar _ (m 1 1))
def W0 {S : Type} [CommRing S] {k : ℕ} (J : Mx g S) (w : TensorCoordinates₂ g k S) : Prop := ∀ a b : S, a ^ 2 + b ^ 2 = 1 → slotwiseTensorAction (fun _ => a • (1 : Mx g S) + b • J) w = w
def NS (G : Type) [Group G] : Prop := ∀ H : Subgroup G, H.FiniteIndex → ¬IsSolvable H
def Elm {G L : Type} [Group G] [Field L] (m : G →* M2 L) : Prop := ∃ v ≠ (0 : Fin 2 → L), (Set.range fun u => Submodule.span L {m u *ᵥ v}).Finite
end
def ShB : Prop := ∀ (g l a : ℕ) (e : Mat ℤ g) (χ : Mx g ℚ) Ω u, Odd l → eᵀ * e = 1 → Lv l χ (AH.blk e 0 0 e) → Den (l ^ a) χ → ActQ χ Ω u →
  let X := fun β => tr (qr (zq (AH.blk e 0 0 e)) *ᵥ ch β) (thetaConstantWithChar Ω)
  let b := fun s : Fin (g + g) → Fin (l ^ a) => rr (l ^ a) (8 • iz s)
  ∃ κ : (Fin (g + g) → Fin (l ^ a)) → ℂ, ∀ β x, (∀ s, κ s * X0 u β x = ∑ m : Fin (g + g) → Fin (l ^ a), tr (qr χ *ᵥ zr (8 • iz m)) (tr (qr χ *ᵥ (-b s)) (X β)) (qr χ *ᵥ x)) ∧
    ((l : ℂ) ^ a) ^ (g + g) * X β (qr χ *ᵥ x) = ∑ s, κ s * tr (b s) (X0 u β) x
def InRow : Prop := AllB fun {K₀ _ g} Φ Z _ _ => ∀ y ∈ Φ.T, ∃ (e : ℕ) (H : MP (CharacteristicVector₂ (g + g)) K₀), H.IsHomogeneous e ∧ MvPolynomial.aeval (nul (Z y)) H ≠ 0 ∧
  ∀ τ, Sieg (Z τ) → MvPolynomial.aeval (nul (Z τ)) H ≠ 0 → τ ∈ Φ.T
def WtRow : Prop := ∀ (G L : Type) [Group G] [Field L] [CharZero L] (m : G →* M2 L) g k, Function.Injective m → NS G →
  Submodule.span L {v : TensorCoordinates₂ g k L | ∃ (u : G) (w : TensorCoordinates₂ g k ℚ), W0 (StandardAlternatingMatrix₂ ℚ g) w ∧ v = slotwiseTensorAction (fun _ => kr g (m u)) fun s => (w s : L)} = ⊤
def LefRow : Prop := AllB fun {_ _ g} Φ _ _ _ => ∀ k z (δ : Mx g ℚ) (w : TensorCoordinates₂ g k ℚ), IsSymplecticMatrix δ → Φ.P z * (δ⁻¹ * StandardAlternatingMatrix₂ ℚ g * δ).map ((↑) : ℚ → ℂ) = I • Φ.P z → z ∈ Φ.T →
  W0 (δ⁻¹ * StandardAlternatingMatrix₂ ℚ g * δ) w → ∃ (N : ℕ) (e : TensorCoordinates₂ g k ℤ), N ≠ 0 ∧ Lef Φ z e ∧ ∀ s, (e s : ℚ) = N * w s
end MumfordTateTateForms.LG.LevelRing
