import ArtinConjecture.SolubleLayers.Lagrangians.SecondIdentityFromFirst
import ArtinConjecture.SolubleLayers.ZetaCocycles.BoundaryAssembly
import ArtinConjecture.SolubleLayers.BoundaryPoints.LayersAndTori
import ArtinConjecture.SolubleLayers.Algebra.Measures.TorusCoordinates
noncomputable section
namespace ArtinSoluble.T.KatzSeriesTwists
open ArtinSoluble.D Z ArtinSoluble.Lines
variable {p : ℕ} [Fact p.Prime] {B : Base p} {F : Flip B} {D : Fields p} {Y : Data D} {L : D.TotallyRealLayer} {𝒯 : Torus Y L} {ι : Type}
  [Fintype ι] [DecidableEq ι] {T : Set (Place p)} {l : L.G → ℤ_[p]} {q : Marked p}

theorem inert (h : Y.IsTestPrime q) : Inert L.K D.g₀ q.w :=
  let ⟨y, d, m, _⟩ := LayerAuxiliary.exists_sq_eq_of_isProbe L h
  ⟨_, inv_mem m, by rw [mul_inv_rev, inv_inv, mul_smul, Place.mem_D.1 (inv_mem d)]⟩

theorem eq_top_of_basis {H : Subgroup (Multiplicative (ι → ℤ_[p]))} (c : IsClosed (H : Set (Multiplicative (ι → ℤ_[p]))))
    (h : ∀ i, .ofAdd (Pi.single i 1) ∈ H) : H = ⊤ := top_unique fun x _ => by
  change x.toAdd ∈ H.toAddSubgroup'
  rw [pi_eq_sum_univ' x.toAdd]
  exact sum_mem fun i _ => TorusCoord.smul_mem_of_isClosed H.toAddSubgroup' c _ (h i)

variable (F D) in
structure FieldsT : Prop extends F.Fits D where
  two_split : ∀ v : QPlace, v.char = 2 → v.D ≤ B.E.toSubgroup
  r₂ : ∀ L : D.TotallyRealLayer, 8 ∣ Nat.card {σ : 𝔾 p ⧸ L.K.toSubgroup // ¬ OverReal L.K D.g₀ σ.out}

variable (F 𝒯 ι) in
structure Chart where
  fieldCompatibility : FieldsT F D
  m : ℕ
  pos : 0 < m
  mu : ∀ g ∈ L.K, (p : ℤ_[p]) ^ m ∣ ArtinSoluble.eps p g - 1
  Q : ι ↪ Marked p
  testFamilyCondition : Y.Probes L (Finset.univ.map Q)
  x : Marked p → L.G → ℤ_[p]
  dual : IsDual L.K 𝒯.S (Finset.univ.map Q) x
  anti : ∀ q ∈ Finset.univ.map Q, ∀ g, x q (L.isConj.θ g) = -x q g

def half (L : D.TotallyRealLayer) : L.G →ₜ* ℤ_[p]ˣ :=
  ⟨D.sqrtEps.comp (Subgroup.inclusion L.le), (Continuous.of_coeHom_comp (f := D.sqrtEps) D.sqrtEps_spec.2.2).comp (continuous_inclusion L.le)⟩

namespace Chart
variable (c : Chart F 𝒯 ι)

theorem probe (i) : Y.IsTestPrime (c.Q i) := c.testFamilyCondition.probe _ (by simp)
theorem std (i) : IsStd L.K (c.Q i) := LayerAuxiliary.isStd_of_isProbe L (c.probe i)
theorem tame (i) : c.x (c.Q i) ∈ Tame L.K (𝒯.S ∪ (c.Q i).w.prime L.K) := c.dual.tame _ (by simp)
theorem inj (i j) : ∀ g ∈ L.K.toSubgroup, g • (c.Q i).w = (c.Q j).w → i = j := fun g hg e =>
  c.Q.injective (c.testFamilyCondition.distinct _ (by simp) _ (by simp) g hg e)

def γ : L.G →ₜ* Multiplicative (ι → ℤ_[p]) :=
  ⟨.mk' (fun g => .ofAdd fun i => c.x (c.Q i) g) fun a b => congrArg Multiplicative.ofAdd (funext fun i => (c.tame i).1.1 a b),
    continuous_ofAdd.comp (continuous_pi fun i => (c.tame i).1.2.1)⟩

theorem γ_τ (j) (h) : c.γ ⟨(c.Q j).τ, h⟩ = .ofAdd (Pi.single j 1) := congrArg Multiplicative.ofAdd <| funext fun i => by
  rw [← inK_of_mem h]
  obtain rfl | n := eq_or_ne i j
  · simpa using c.dual.τ (c.Q i) (by simp)
  · simpa [n] using Homs.τ (c.tame i).1 (c.std j) fun k => k.elim (𝒯.testPrime_mem_lines (c.probe j)).2.1 fun ⟨g, a, b⟩ => n (c.inj i j g a b)

abbrev X : ArtinSoluble.T.Setting B ι (Multiplicative (ι → ℤ_[p])) where
  seven_le := D.seven_le
  two_split := c.fieldCompatibility.two_split
  m := c.m
  one_le := c.pos
  K := L.K
  le_E g h := (c.fieldCompatibility.E g).1 (D.K_le_E h.1)
  mu := c.mu
  c := D.g₀
  conj_mem g := (L.isConj.conj g).2
  sq := L.isConj.sq
  not_mem := mt (c.fieldCompatibility.E _).2 ZetaCocycleBoundary.g₀_not_mem
  eps_c := by simp [D.eps_g₀]
  r₂ := c.fieldCompatibility.r₂ L
  half := half L
  half_sq _ := D.sqrtEps_spec.1 _
  half_one g := by
    rw [← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p, ← PadicInt.ker_toZMod, RingHom.sub_mem_ker_iff, map_one]
    exact D.sqrtEps_spec.2.1 _
  S := 𝒯.S
  level := 𝒯.modulus.level
  split w hw := ⟨𝒯.modulus.conj w hw, fun ⟨g, hg, e⟩ => ZetaCocycleBoundary.g₀_not_mem (D.K_le_E ((mul_mem_cancel_left (inv_mem (L.le hg))).1
    (𝒯.modulus.split w hw (Subgroup.mem_inf.2 ⟨Place.mem_D.2 (by rw [mul_smul, ← e, inv_smul_smul]),
      mul_mem (inv_mem (D.K_le_F hg.1)) (D.Ω_galois.1 D.g₀_mem)⟩))))⟩
  q := c.Q
  deep i := (c.std i).1
  inert i := inert (c.probe i)
  distinct i j := fun ⟨g, a, b⟩ => (c.inj j i g a b).symm
  zpFinite := inferInstance
  torsionFree := inferInstance
  γ := c.γ
  surj := c.γ.toMonoidHom.range_eq_top.1 (eq_top_of_basis (isCompact_range c.γ.continuous).isClosed fun i => ⟨_, c.γ_τ i (c.std i).isTau.1.2⟩)
  anti g h e := by rw [show h = L.isConj.θ g from Subtype.ext e]; exact funext fun i => c.anti (c.Q i) (by simp) g
  unr w hw g hg := funext fun i => (c.tame i).1.2.2 w (fun k => hw (k.imp_right fun k => Set.mem_iUnion.2 ⟨i, k⟩)) g hg
  free i := ⟨⟨⟨⟨fun v => .ofAdd (v.toAdd i), rfl⟩, fun _ _ => rfl⟩, continuous_apply (A := fun _ => ℤ_[p]) i⟩,
    (congrFun (c.γ_τ i _) i).trans (Pi.single_eq_same _ _), fun j n => (congrFun (c.γ_τ j _) i).trans (Pi.single_eq_of_ne' (M := fun _ => ℤ_[p]) n _)⟩

theorem modulus_eq (J : Finset ι) : c.X.modulus J = lev L.K 𝒯.S (J.map c.Q) := by
  ext; simp [Setting.modulus, lev]

theorem level (J : Finset ι) : IsLevel L.K (c.X.modulus J) := c.modulus_eq J ▸ isLevel_lev 𝒯.modulus.level _

end Chart
end ArtinSoluble.T.KatzSeriesTwists
