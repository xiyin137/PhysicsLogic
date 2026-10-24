# Hard Classic Physics Questions and Answers

## 1. Supermoduli-slice ambiguity at degeneration boundaries

**Question.** Fix a genus-\(g\) heterotic \(n\)-point amplitude in a stable,
tachyon-free ten-dimensional background, with \(n\ge3\) massless external
states at generic complex
momenta so that ordinary infrared poles are avoided. Two admissible
supermoduli gauge slices differ by a total derivative in the interior of
punctured moduli space, but the compactified space has degeneration
boundaries. Does the integrated on-shell amplitude acquire a genuine
slice-dependent \(S\)-matrix ambiguity?

**Answer.** No new on-shell \(S\)-matrix ambiguity remains, but the reason is
not that the total derivative can simply be discarded. Its integral must be
examined on every boundary of the compactified punctured moduli space.

The artificial little boundaries around picture-changing/spurious-pole
locations give no contribution, and the nonseparating degeneration gives none
in the tachyon-free theory. At a separating degeneration, if both components
carry more than one external vertex, the plumbing parameter \(t\) comes with
a factor
\[
|t|^{(\sum_{i\in S_1}k_i)^2},
\]
so the boundary term is killed by analytic continuation in the generic
external momenta.

Only two distributions of external vertices survive. If all \(n\) vertices
lie on one component, the other component supplies a zero-momentum dilaton.
The soft-dilaton relation turns the term into
\[
\left(2T\frac{\partial}{\partial T}
 +10\lambda\frac{\partial}{\partial\lambda}\right)A_n,
\]
so after summing genera it is absorbed by finite redefinitions
\[
T\mapsto T(1+2C),\qquad
\lambda\mapsto\lambda(1+10C).
\]
If \(n-1\) vertices lie on one component and one massless external vertex on
the other, the surviving term is an external-leg/two-point effect and is
absorbed into a multiplicative renormalization of that vertex; the alternate
placement vanishes by gauge invariance. Thus the boundary analysis leaves
parameter and external-vertex redefinitions, not a new observable ambiguity.

*Source: [Atick, Moore, and Sen 1988](references/paradigm/string-theory/atick-moore-sen-1988/catoptric-tadpoles-1988.pdf), printed pp. 43–46.*

## 2. A triple pinch that cancels a Regge singularity

**Question.** Two-Reggeon exchange has a would-be Gribov–Pomeranchuk
singularity at the first nonsense integer \(\ell=J_a+J_b-1\). In the same
amplitude, the normal two-particle threshold, a Reggeon–particle threshold,
and the two-Reggeon contour cut meet in a triple Landau pinch at exactly that
point. Does the pinch add a physical singularity or remove the would-be one?
Decide by tracking the pinch from the natural boundary value after crossing
only the normal-threshold cut, only the Reggeon–particle cut, or only the
two-Reggeon cut.

**Answer.** The Landau solution does not itself tell which sheet carries a
singularity. With \(N\) the normal-threshold cut, \(RP\) the
Reggeon–particle cut, and \(RR\) the two-Reggeon contour cut, the triple point
\(X\) is absent on the natural sheet. It is present on each mixed lower
sheet: under \(N\) while remaining over \(RP\), and under \(RP\) while
remaining over \(N\).

The crucial continuation is the one under \(RR\). There the two relevant
Cutkosky-residue contributions occur with opposite signs and cancel at \(X\),
so the triple pinch is absent on that sheet. When the lower-sheet pieces are
assembled, this pattern cancels the would-be Gribov–Pomeranchuk singularity
rather than adding a new physical singularity. The physical conclusion is a
sheet-and-residue statement, not the mere existence of a Landau solution.

*Source: [Olive and Polkinghorne 1968](references/classic-qna/olive_mandelstam_cuts.pdf), printed pp. 1477–1479.*

## 3. The anomalous cut hidden by off-shell unitarity

**Question.** In a spinless \(S\)-wave model of \(2\pi\to N\bar N\), impose
two-pion unitarity with both external nucleons off shell at
\(\mathcal M^2<\mu^2\), then continue
\(\mathcal M^2\to M^2+i0\). Does this always give the physical boundary value
below the physical \(N\bar N\) threshold? Compare ordinary nucleon exchange
with exchange of a stable lighter baryon of mass \(m_B<M\).

**Answer.** For ordinary nucleon exchange, the exchange branch point reaches
the two-pion endpoint \(4\mu^2\) only at
\(\mathcal M^2=M^2+\mu^2\). The continuation from
\(\mathcal M^2<\mu^2\) to \(M^2+i0\) never crosses that value, so the naive
continuation of the two-pion unitarity formula is the physical boundary
value.

For exchange of a stable baryon with mass \(m_B<M\), the branch point reaches
the endpoint already at
\[
\mathcal M^2=m_B^2+\mu^2.
\]
If
\[
M^2>m_B^2+\mu^2,
\]
the \(+i0\) continuation crosses it. The branch point is carried around the
endpoint and the dispersive contour must be deformed. The deformation adds an
anomalous discontinuity on
\[
t_1<t<4\mu^2,
\qquad
t_1=-m_B^2+2(M^2+\mu^2)
      -\frac{(M^2-\mu^2)^2}{m_B^2}.
\]
Thus the off-shell unitarity formula fails on the physical boundary only in
the lighter-stable-exchange case, and only by this precisely supported extra
cut.

*Source: [Mandelstam 1960](references/classic-qna/mandelstam_anomalous_1960.pdf), printed pp. 85–87.*

## 4. The global sectors missed by local small-box quantization

**Question.** Put pure four-dimensional \(\mathcal N=1\) \(PSU(N)\) gauge
theory on \(T^3\), with one unit of magnetic flux in the \(z\) direction,
\(PQ=e^{2\pi i/N}QP\). The classical flat connection is isolated, has no
adjoint zero modes, and local small-box quantization produces one bosonic
vacuum. If gauge transformations periodic only up to the center are included,
is that the full supersymmetric index? What is the refined answer at fixed
\(\theta\) and electric flux \(e\in(\mathbb Z_N)^3\), after removing the
universal fixed-\(\theta\) phase?

**Answer.** The local one-vacuum calculation is not the full answer. Let
\(T_x,T_y,T_z\) be the center-periodic large gauge transformations associated
with the three cycles. \(T_x\) and \(T_y\) can be chosen constant, but the
transformation parallel to the magnetic flux obeys
\[
T_z^N=T,
\]
where \(T\) is an ordinary winding-one gauge transformation.

At fixed \(\theta\), \(T\) acts by its prescribed \(\theta\)-phase. The
states
\[
|\Omega\rangle,\quad
T_z|\Omega\rangle,\quad\ldots,\quad
T_z^{N-1}|\Omega\rangle
\]
are therefore \(N\) distinct semiclassical sectors, each carrying one
bosonic vacuum. Diagonalizing \(T_z\) distributes them over the electric
fluxes parallel to the imposed magnetic flux. After the fixed
\(\theta\)-phase is removed,
\[
I(e_x,e_y,e_z;m_z=1)=
\begin{cases}
1,&e_x=e_y=0\quad\text{for any }e_z\in\mathbb Z_N,\\
0,&\text{otherwise}.
\end{cases}
\]
The unrefined index is \(N\), not one.

*Source: [Witten 1982](references/witten-index/witten-1982/witten-1982.pdf), printed pp. 284–288 and 298.*

## 5. Why a relativistic threshold cannot be purely repulsive

**Question.** Can a weak, everywhere-repulsive finite-range potential be the
threshold limit of a relativistic spinless two-body amplitude obeying
analyticity, unitarity, and positivity of the physical absorptive part? What
happens in complex angular momentum as the crossed-channel two-particle
threshold is continued from above to below threshold?

**Answer.** No. As the two-particle threshold is approached, analyticity and
unitarity force infinitely many Regge poles to accumulate at
\[
\operatorname{Re}\ell=-\frac12.
\]
Continued just below threshold, the complex-conjugate accumulating family
gives an oscillatory contribution to the crossed-channel absorptive part.
That contribution alone cannot have the required positive sign.

Positivity therefore forces an additional real Regge pole with
\[
\ell>-\frac12
\]
below threshold. In the weak nonrelativistic limit the pole parameter obeys
\[
g^2=-\int_0^\infty u(r)r\,dr.
\]
The required real pole has \(g^2>0\), so
\[
\int_0^\infty u(r)r\,dr<0.
\]
With the convention \(u(r)>0\) for repulsion, an interaction repulsive at
every distance has a positive moment and cannot satisfy the simultaneous
relativistic assumptions. The obstruction is the threshold accumulation plus
the positivity-forced real pole.

*Source: [Gribov and Pomeranchuk 1963](references/paradigm/scattering/gribov-pomeranchuk-1963-regge-landau.pdf), printed pp. 1387–1390.*

## 6. The supergravity instanton loophole that closes

**Question.** Can a complete, nonsingular, finite-action, one-ended
asymptotically Euclidean Einstein instanton in pure four-dimensional
\(\mathcal N=1\) supergravity generate a gravitino mass? Resolve the apparent
zero-mode loophole.

**Answer.** A Rarita–Schwinger mode of the form
\(\psi_\mu=D_\mu\epsilon\) is gauge only when \(\epsilon\) vanishes at
infinity. A growing \(\epsilon\) gives a nonnormalizable mode. A parameter
approaching a constant asymptotic spinor is not a gauge redundancy; when
\(D_\mu\epsilon\) is normalizable, it produces a physical zero mode.
Generically the four constant asymptotic spinors therefore give four zero
modes, too many for a gravitino bilinear.

The apparent loophole is a self-dual or anti-self-dual curvature background.
For one chirality, two constant-asymptotic spinors can extend to covariantly
constant spinors, so
\[
D_\mu\epsilon=0
\]
and those two candidate modes disappear. The integrability condition is
\[
R_{\mu\nu ab}\sigma^{ab}\epsilon=0.
\]
That leaves two same-chirality modes, apparently enough for a bilinear.

The mechanism still cannot generate a mass. First, there is no complete,
one-ended asymptotically Euclidean self-dual gravitational instanton of the
required type. Second, pure supergravity has no massless spin-\(1/2\) field
that could provide the extra helicity states of a massive gravitino. The
two-mode count diagnoses an impossible background; it is not a dynamical mass
mechanism.

*Source: [Witten 1981](references/paradigm/qft/witten-dynamical-supersymmetry-breaking-1981/witten-dynamical-supersymmetry-breaking-1981.pdf), printed pp. 548–550.*

## 7. A probe that must wrap twice

**Question.** Type I theory on \(T^2\) without vector structure has a D1 probe
localized on \(T^2\) that is blind to the anticommuting background holonomies.
Under T-duality it becomes a D3 probe of the rank-reduced orientifold, whose
worldvolume current algebra must still match the original probe. What global
D3 configuration makes the probe spectra agree?

**Answer.** The dual D3 does not wrap the orientifold once. The no-vector-
structure orientifold torus is half the usual dual size in each direction,
whereas the localized Type-I D1 has the ordinary integer winding spectrum.
To reproduce that spectrum, the D3 must wrap twice over the dual orientifold.

Before the orientifold projection, this double cover is represented by two
D3-branes with a \(U(2)/\mathbb Z_2\) flat connection whose holonomies obey
\[
AB=-BA.
\]
In the adjoint representation they commute, with eigenvalue pairs
\((\pm1,\pm1)\). The resulting half-unit momentum shifts give the lattice
\(\tfrac12\Gamma\), exactly compensating the half-sized dual torus.

At a generic point with \(k\) sevenbranes, the double wrapping gives two
copies of the chiral 3–7 zero modes. Their current algebra is therefore
level two, matching the original Type-I/heterotic probe. A generic appeal to
discrete \(B\)-flux is not enough; the probe-level match requires the
double-wrapped D3 and its nontrivial worldvolume bundle.

*Source: [Witten 1997](https://arxiv.org/abs/hep-th/9712028), preprint pp. 18–20.*

## 8. The force correlator that gives drag

**Question.** Retain only the momentum of a heavy tagged particle as the slow
variable in a closed equilibrium liquid. The particle has a nonzero drag
coefficient. Yet the zero-frequency integral of the
autocorrelation of the actual microscopic force has a short positive
collision peak cancelled by a slow negative tail, so the integral vanishes
even in the infinite-system limit. What exact correlator determines the drag
instead, and why does it avoid the cancellation rather than merely hiding it
behind a white-noise approximation?

**Answer.** The drag is not determined by the full mechanical-force
correlator evolved with the full Liouville operator. Set
\(A=p_{\rm tag}\), the tagged-particle momentum, and let \(P\) be the
thermal inner-product projection onto the one-dimensional subspace spanned by
that variable. The relevant force is the orthogonal or “random” force
\[
f(0)=Q\,iL A,\qquad Q=1-P,
\]
and it must be evolved with the complementary propagator,
\[
f(t)=e^{\,tQ iL}f(0),
\]
not with \(e^{\,tiL}\).

Mori’s exact memory kernel is
\[
\phi(t)=\frac{(f(t),f(0)^*)}{(A,A^*)}.
\]
Because \(Q\)-evolution keeps the force orthogonal to the retained slow
variable, this correlator excludes the slow relaxation mode that produces the
negative tail in the full-force correlator. In Laplace form Mori's exact
relation for the full-force correlator is
\[
\Phi(z)=\phi(z)-\phi(z)E(z)\phi(z),
\]
so its microscopic positive area is cancelled by a long tail. The drag is
the zero-frequency memory kernel—or, under clean scale separation, the
intermediate-time plateau integral before the slow tail—not
\(\int_0^\infty\Phi(t)\,dt\). This distinction is an exact projection
identity; a Markov or white-noise approximation is only a later optional
approximation.

*Source: [Mori 1965](references/paradigm/statistical-mechanics/mori-1965/mori-1965.pdf), printed pp. 424–426 and 431–433.*

## 9. The missing source term for a charged heterotic string

**Question.** A fundamental heterotic string can carry gauge charge through
chiral left-moving internal coordinates. In the low-energy spacetime action
the same gauge field enters \(H=dB-\Omega_3(A)\). Varying the apparent
bulk-plus-string action then gives an explicitly gauge-dependent term in the
gauge-field equation at the string source. Can such a charged string be a
consistent classical source, and what restores a gauge-covariant source
equation?

**Answer.** The apparent inconsistency comes from mixing orders in the
worldsheet expansion. The Chern–Simons contribution to \(H\) arises from a
two-loop sigma-model beta-function effect. Once that term is retained in the
spacetime action, the source action cannot be kept at its naive tree-level
form.

The chiral left-moving internal fields coupled to \(A_\mu\) generate a
one-loop worldsheet effective action. Varying that action supplies an
additional localized gauge-current term. Using the \(B\)-field equation, its
variation cancels the gauge-noninvariant term produced by varying
\(\Omega_3(A)\) at the string source. For the backgrounds analyzed by Sen,
the remaining pullback term vanishes because
\[
\partial_\mu A_\nu^{(I)}\,\partial_m X^\mu\partial_n X^\nu=0.
\]
The charged string is therefore a consistent source; the bad equation came
from keeping a higher-loop bulk correction while omitting the same-order
worldsheet source contribution.

*Source: [Sen 1992](https://arxiv.org/abs/hep-th/9206016), preprint pp. 2–3 and 6.*

## 10. The magnetic branch that disappears when its variables fail

**Question.** An infrared magnetic description of four-dimensional
\(\mathcal N=1\) SQCD with \(N_c+2\le N_f<3N_c\) has gauge group
\(SU(N_f-N_c)\), magnetic quarks
\(q,\tilde q\), an elementary meson \(M\), and \(W=Mq\tilde q\). At
\(q=\tilde q=0\), the naive magnetic \(F\)-terms seem to allow meson ranks
forbidden by the original electric \(SU(N_c)\) theory. Why is this apparent
high-rank magnetic branch not a vacuum?

**Answer.** If \(M\) has rank \(r\), then \(r\) magnetic flavors become
massive. For \(r\le N_c-2\), the remaining magnetic theory stays in the
appropriate non-Abelian Coulomb regime and its baryonic directions reproduce
the electric branches. The naive elementary-field analysis fails when
\[
r\ge N_c-1.
\]

At that rank, after the heavy block \(M_0\) is integrated out, the remaining
\(SU(N_f-N_c)\) theory has \(N_f-N_c+1\) flavors and confines. Its light
variables are no longer the elementary \(q,\tilde q\), but composites
\[
N=\tilde q q,\qquad
b=q^{N_f-N_c},\qquad
\tilde b=\tilde q^{N_f-N_c}.
\]
With the paper's normalization of the magnetic baryons, the confining
dynamics generates
\[
W_{\mathrm{eff}}
=\operatorname{Tr}(\widehat M N)
 +\frac{bN\tilde b-\det N}
 {\Lambda^{\,2N_f-4N_c+1}\det M_0}.
\]
Its \(F\)-terms set \(N=0\) and restore the electric meson–baryon constraint
in the precise form
\[
B\tilde B
=-\frac{\tilde b b}{\Lambda^{\,2N_f-4N_c+1}}
=(\det M_0)\widehat M.
\]
The “extra” high-rank \(M\) directions were artifacts of using weakly
coupled magnetic variables after the relevant magnetic theory had entered its
confining phase.

*Source: [Seiberg 1994](https://arxiv.org/abs/hep-th/9411149), preprint pp. 10–11.*
