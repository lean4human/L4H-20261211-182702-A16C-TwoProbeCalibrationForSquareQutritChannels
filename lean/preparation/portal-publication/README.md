# Lean4Human publication

**Status: preparing**

The portal freezes the statement below and registers the exact [Lean target](../../targets/proposition/Target.lean). The [Mathesis worksheet](../../PROPOSITION.md) describes source review and admission.

## Title

    Two probes for maximal imaginarity freezing in square qutrit channels

## Original statement

    Fix $0<\alpha<1$ and $0<\beta\le 1$. For a real qutrit-to-qutrit channel, the least number of fixed maximally imaginary pure probes whose freezing guarantees freezing on every maximally imaginary pure input is two. In the reference basis $e_1,e_2,e_3$, the following pair suffices.
    $$v_\pm=\frac{e_1\pm e_3}{\sqrt{2}},\qquad
    \psi_\pm=\frac{e_2+i v_\pm}{\sqrt{2}}.$$
    Every real channel that freezes both of these probes is conjugation by a real orthogonal matrix. For every single maximally imaginary pure probe, there is a real qutrit-to-qutrit channel that freezes it and loses the maximum on another maximally imaginary pure input.

## Source or original work

    Trureturing finite-calibration note, opening paragraph and subsection on two probes for square qutrit channels. Trureturing formalization request 1986, exact square qutrit calibration subsection. Tong, Zheng, Wu and Wu provide the conjugate measure and freezing context in the preprint cited below.

## Definitions and assumptions

    Use the reference basis for entrywise conjugation $\bar{\rho}$. A real channel has a finite family of real $3\times3$ Kraus matrices $K_a$ with $\sum_a K_a^{\mathsf T}K_a=I_3$ and acts by $\Phi(X)=\sum_a K_a X K_a^{\mathsf T}$. Write $\rho_\psi=\psi\psi^\dagger$ for the state of a unit vector $\psi$. The unified conjugate divergence is
    $$M_{\alpha,\beta}^{H}(\rho)=
    \frac{1-(\operatorname{Tr}(\rho^\alpha\bar{\rho}^{\,1-\alpha}))^\beta}
         {(1-\alpha)\beta}.$$
    Use spectral powers, including for singular states. The maximum is $1/((1-\alpha)\beta)$ and is attained exactly when the supports of $\rho$ and $\bar{\rho}$ are orthogonal. For a pure state this is equivalent to $\psi^{\mathsf T}\psi=0$. A probe freezes when $\Phi(\rho_\psi)$ still attains that maximum, equivalently when $(K_a\psi)^{\mathsf T}(K_b\psi)=0$ for every pair of Kraus indices. The Lean target uses this equivalent bilinear condition.
