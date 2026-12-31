import AnabelianGeometry.ProPGrothendieckConjecture.CuspidalExtensions.Assembly.Main

noncomputable section
namespace ProPGrothendieck.AbsoluteGenusZero
open Multiplicative ProPGrothendieck.CuspidalExtension Function
open ProPGrothendieck.MeasureValuedCocycles (Pf cy)
open scoped Classical
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] (S : CuspidalExtension.ProPSurfaceGroup p 0 r P)
def Cusp₂ : Type := {c : ℤ_[p] → P // ∃ i q, ∀ t, c t = q * S.c i (ofAdd t) * q⁻¹}
instance : MulAction P (Cusp₂ S) where
  smul q c := ⟨fun t => q * c.1 t * q⁻¹, by obtain ⟨i, y, h⟩ := c.2; exact ⟨i, q * y, fun t => by simp [h, mul_assoc]⟩⟩
  one_smul c := Subtype.ext (funext fun t => show 1 * c.1 t * 1⁻¹ = _ by simp)
  mul_smul x y c := Subtype.ext (funext fun t => show x * y * c.1 t * (x * y)⁻¹ = x * (y * c.1 t * y⁻¹) * x⁻¹ by simp [mul_assoc])
def CuspidalAut : Subgroup (MulAut P × ℤ_[p]ˣ × Equiv.Perm (Cusp₂ S)) where
  carrier := {κ | Continuous κ.1 ∧ Continuous κ.1.symm ∧ ∀ a t, κ.1 (a.1 t) = (κ.2.2 a).1 (κ.2.1 * t)}
  one_mem' := ⟨continuous_id, continuous_id, fun a t => by simp⟩
  mul_mem' {x y} h k := ⟨h.1.comp k.1, k.2.1.comp h.2.1, fun a t => by simp [k.2.2, h.2.2, mul_assoc]⟩
  inv_mem' {x} h := ⟨h.2.1, h.1, fun a t => x.1.injective (by simp [h.2.2])⟩
variable {S} (κ : CuspidalAut S) (O : Subgroup P)
def CuspidalAut.mp : Subgroup P := O.map κ.1.1.toMonoidHom
def SameCuspClass (a b : Cusp₂ S) : Prop := ∃ y ∈ O, a = y • b
def CuspidalAut.PreservesLayerAndCuspClasses : Prop := CuspidalAut.mp κ O = O ∧ ∀ a, SameCuspClass O (κ.1.2.2 a) a
def gn (a : Cusp₂ S) : P := a.1 1 ^ O.relIndex (Subgroup.zpowers (a.1 1))
def IsCuspCharacter (e : Cusp₂ S → ℤ_[p]) (ψ : P → ℤ_[p]) : Prop := ContinuousOn ψ O ∧ (∀ x ∈ O, ∀ y ∈ O, ψ (x * y) = ψ x + ψ y) ∧ ∀ a, ψ (gn O a) = e a
def dv (a b c : Cusp₂ S) : ℤ_[p] := (if SameCuspClass O c a then 1 else 0) - if SameCuspClass O c b then 1 else 0
def ps (a b : Cusp₂ S) : P → ℤ_[p] := Classical.epsilon (IsCuspCharacter O (dv O a b))
def sb (a b : Cusp₂ S) (n : ℕ) : Subgroup P := Subgroup.closure {y | y ∈ O ∧ (p : ℤ_[p]) ^ n ∣ ps O a b y}
def ThreeDistinctCuspClasses (a b c : Cusp₂ S) : Prop := ¬ SameCuspClass O a b ∧ ¬ SameCuspClass O c a ∧ ¬ SameCuspClass O c b
def IsCuspTransversal (T : Finset (Cusp₂ S)) : Prop := ∀ a, ∃! b, b ∈ T ∧ SameCuspClass O a b
variable (p) in
def IsFreeProPOn {I : Type} (x : I → P) : Prop := (∀ i, x i ∈ O) ∧ ∀ (D : Type) [Group D] [Finite D], IsPGroup p D → ∀ v : I → D,
  ∃! t : O →* D, IsLocallyConstant t ∧ ∀ i (y : O), y = x i → t y = v i
variable (S)
inductive IsLayer₂ : Subgroup P → Prop
  | top : IsLayer₂ ⊤
  | step {N : Subgroup P} {a b : Cusp₂ S} (n : ℕ) : IsLayer₂ N → ¬ SameCuspClass N a b → IsLayer₂ (sb N a b n)
def IsGenusZeroSubgroup : Prop := IsOpen (O : Set P) ∧ ∃ (T : Finset (Cusp₂ S)) (o : Cusp₂ S), IsCuspTransversal O T ∧ 3 ≤ T.card ∧ o ∈ T ∧ IsFreeProPOn p O (fun b : T.erase o => gn O b.1) ∧ ∀ e ψ, IsCuspCharacter O e ψ → ∑ b ∈ T, e b = 0
structure LayerProperties : Prop where
  free : ∀ (T : Finset (Cusp₂ S)), IsCuspTransversal O T → ∀ o ∈ T, IsFreeProPOn p O fun b : T.erase o => gn O b.1
  ex : ∀ T e, IsCuspTransversal O T → (∀ a b : Cusp₂ S, SameCuspClass O a b → e a = e b) → ∑ b ∈ T, e b = 0 → ∃ ψ, IsCuspCharacter O e ψ
  sum : ∀ (T : Finset (Cusp₂ S)) e ψ, IsCuspTransversal O T → IsCuspCharacter O e ψ → ∑ b ∈ T, e b = 0
  un : ∀ (e : Cusp₂ S → ℤ_[p]) ψ ψ', IsCuspCharacter O e ψ → IsCuspCharacter O e ψ' → ∀ y ∈ O, ψ y = ψ' y
  ps : ∀ a b : Cusp₂ S, IsCuspCharacter O (dv O a b) (ps O a b)
  cusp : ∀ a : Cusp₂ S, ∃ k : ℕ, gn O a = a.1 (p ^ k) ∧ (∀ t, a.1 t ∈ O ↔ (p : ℤ_[p]) ^ k ∣ t) ∧ ∀ e ψ t, IsCuspCharacter O e ψ → ψ (a.1 (p ^ k * t)) = t * e a
  stab : ∀ (a : Cusp₂ S) e ψ, IsCuspCharacter O e ψ → e a = 0 → ∀ y ∈ O, y • a = a → ψ y = 0
  mem : ∀ (a b : Cusp₂ S) n y, y ∈ sb O a b n ↔ y ∈ O ∧ (p : ℤ_[p]) ^ n ∣ AbsoluteGenusZero.ps O a b y
  ram : ∀ (a b : Cusp₂ S) n, ¬ SameCuspClass O a b → ∀ c, (ThreeDistinctCuspClasses O a b c → gn (sb O a b n) c = gn O c) ∧ (¬ ThreeDistinctCuspClasses O a b c → gn (sb O a b n) c = gn O c ^ p ^ n ∧ ∀ c', SameCuspClass O c' c → SameCuspClass (sb O a b n) c' c)
variable {S}
end
def xr {k : Type} [Field k] (a b c d : k) : k := (d - a) * (c - b) / ((d - b) * (c - a))
section
variable {p : ℕ} [Fact p.Prime] {r : ℕ} {P : Type} [Group P] [TopologicalSpace P] {S : CuspidalExtension.ProPSurfaceGroup p 0 r P} {k : Type} [Field k] (u : Subgroup P → Cusp₂ S → k)
def cr (O : Subgroup P) (a b c d : Cusp₂ S) : k := xr (u O a) (u O b) (u O c) (u O d)
def Tr (g : k → k) (κ : CuspidalAut S) (O : Subgroup P) (a b c d : Cusp₂ S) : Prop := cr u (CuspidalAut.mp κ O) (κ.1.2.2 a) (κ.1.2.2 b) (κ.1.2.2 c) (κ.1.2.2 d) = g (cr u O a b c d)
def TransportsAllCrossRatios (g : k → k) (κ : CuspidalAut S) : Prop := ∀ O a b c d, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → Tr u g κ O a b c d
structure At (ζ : ℕ → k) : Prop where
  prim : ∀ n, IsPrimitiveRoot (ζ n) (p ^ n)
  sep : ∀ O a b, IsLayer₂ S O → (u O a = u O b ↔ SameCuspClass O a b)
  root : ∀ O a b c d n, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → cr u (sb O a b n) a b c d ^ p ^ n = cr u O a b c d
  deck : ∀ O a b c d n, IsLayer₂ S O → ThreeDistinctCuspClasses O a b c → ThreeDistinctCuspClasses O a b d → ∀ y ∈ O, cr u (sb O a b n) a b c (y • d) = ζ n ^ (ps O a b y).appr n * cr u (sb O a b n) a b c d
  inn : ∀ (κ : CuspidalAut S) q, κ.1 = (MulAut.conj q, 1, MulAction.toPerm q) → TransportsAllCrossRatios u id κ
end
def ForAllGenusZeroSurfaceGroups (T : ∀ (p : ℕ) [Fact p.Prime] (r : ℕ) (P : Type) [Group P] [TopologicalSpace P], CuspidalExtension.ProPSurfaceGroup p 0 r P → Prop) : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (n : ℕ) (P : Type) [Group P] [TopologicalSpace P] [Pf P] (S : CuspidalExtension.ProPSurfaceGroup p 0 (n + 3) P), T p (n + 3) P S
end ProPGrothendieck.AbsoluteGenusZero
