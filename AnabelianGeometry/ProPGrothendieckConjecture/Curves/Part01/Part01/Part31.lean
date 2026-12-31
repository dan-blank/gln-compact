import AnabelianGeometry.ProPGrothendieckConjecture.Curves.Part01.Part01.Part19

noncomputable section
namespace ProPGrothendieck.CurveTowers.A.P
open Multiplicative Filter Topology ProPGrothendieck.CuspidalExtension ProPGrothendieck.MeasureValuedCocycles ProPGrothendieck.OrbifoldSurfaceGroup
variable {p : ℕ} [hp : Fact p.Prime] {g k : ℕ} {G : Type} [Group G] [TopologicalSpace G] [Pf G]
def functionsByActingGroup (p : ℕ) [Fact p.Prime] (X Γ : Type) : Type := (X → ℤ_[p]) × Γ
section
variable {X Γ : Type} [Group Γ] [MulAction Γ X]
instance rcM : Mul (functionsByActingGroup p X Γ) := ⟨fun a b => (fun x => a.1 x + b.1 (a.2⁻¹ • x), a.2 * b.2)⟩
instance rcO : One (functionsByActingGroup p X Γ) := ⟨(0, 1)⟩
instance rcI : Inv (functionsByActingGroup p X Γ) := ⟨fun a => (fun x => -a.1 (a.2 • x), a.2⁻¹)⟩
instance rcG : Group (functionsByActingGroup p X Γ) := Group.ofLeftAxioms
  (fun a b c => Prod.ext (funext fun x => show a.1 x + b.1 (a.2⁻¹ • x) + c.1 ((a.2 * b.2)⁻¹ • x) = a.1 x + (b.1 (a.2⁻¹ • x) + c.1 (b.2⁻¹ • a.2⁻¹ • x)) by rw [mul_inv_rev, mul_smul, add_assoc]) (mul_assoc _ _ _))
  (fun a => Prod.ext (funext fun x => show 0 + a.1 ((1 : Γ)⁻¹ • x) = a.1 x by simp) (one_mul _))
  fun a => Prod.ext (funext fun x => show -a.1 (a.2 • x) + a.1 (a.2⁻¹⁻¹ • x) = 0 by simp) (inv_mul_cancel _)
theorem continuous_hom_of_isOpen_ker {D : Type} [Group D] [TopologicalSpace D] [ContinuousMul D] (f : G →* D) (o : IsOpen (f.ker : Set G)) : Continuous f :=
  continuous_of_continuousAt_one f (continuousAt_const.congr (Filter.mem_of_superset (o.mem_nhds f.ker.one_mem) fun _ m => Eq.symm m))
end
end ProPGrothendieck.CurveTowers.A.P
