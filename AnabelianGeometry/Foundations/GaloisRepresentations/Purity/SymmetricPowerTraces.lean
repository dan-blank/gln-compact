import AnabelianGeometry.Foundations.Statements.PurityGLn.CuspidalEigensystems
import AnabelianGeometry.Foundations.EtaleCohomology.Pushforward.CharpolyRootsInverse
noncomputable section
open Classical Polynomial
namespace PadicSections.G.PurityGeneralLinear.SymmetricPowerTraces
open FunctionFieldLanglands.LocalSystemEquidistribution.RealPushforwardRoots
theorem eqv {α β γ : Type} [Fintype α] [Fintype β] (f : α → γ) (g : β → γ) (h : Finset.univ.val.map f = Finset.univ.val.map g) : ∃ e : α ≃ β, ∀ a, g (e a) = f a := by
  refine ⟨Equiv.ofFiberEquiv (f := f) (g := g) fun c => Fintype.equivOfCardEq ?_, fun a => Equiv.ofFiberEquiv_map _ a⟩
  have := congrArg (Multiset.count c) h
  rw [Multiset.count_map, Multiset.count_map] at this
  simp only [Fintype.card_subtype, eq_comm (b := c)]
  exact this
variable {r k : ℕ} {R : Type} [CommRing R]
def cl (f : Fin k → Fin r) : Sym (Fin r) k := ⟨Finset.univ.val.map f, by simp⟩
variable {l : ℕ} [Fact l.Prime]
end PadicSections.G.PurityGeneralLinear.SymmetricPowerTraces
