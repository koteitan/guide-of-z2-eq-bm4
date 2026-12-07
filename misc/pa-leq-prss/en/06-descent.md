[←← Root](../README.md) | [← Previous](05-machine.md) | [English](06-descent.md) | [Japanese](../ja/06-descent.md)

# 6. Proof of the one-step descent

Prerequisites

| Chapter | Terms used here |
|---|---|
| (none) | sum, product and power of ordinals, supremum, countable ordinal, well-founded induction |
| [1 PrSS](01-prss.md) | sequence, length, parent, expansion $`A[n]`$, bad root, good part, bad part, seed $`T_m`$, generated sequence $`\mathcal G`$, one-step expansion, the PrSS order $`\lt`$ |
| [4 Turning derivations into programs](04-calculus.md) | type, rank $`\mathrm{rk}`$, parameter $`\mathrm{Par}`$, argument types $`\mathrm{args}`$, Property 1, context, program, rules (1) to (5), rank bound $`V`$, depth, value, captured values, body, token, $`\mathbf 0`$, configuration, step, $`c_D`$ |
| [5 Executions and embedding](05-machine.md) | initial configuration $`K_0`$, execution, extending an execution by one step, Proposition 1, $`\mathrm{ord}`$, $`\mathrm{ht}`$, Property 1 |

This chapter proves [Proposition 1 of chapter 5](05-machine.md#52-one-step-descent). For every presentation $`\varphi`$ and every derivation $`D`$ of $`\mathrm{Min}(\varphi)`$ from PA, $`c_D`$ satisfies Proposition 1 with $`h := V + 3`$. Here $`V`$ is the rank bound of [Definition 9 of chapter 4](04-calculus.md#44-the-challenger). This completes the proofs of [Theorem 2 of chapter 3](03-main.md#33-shape-of-the-prss-lower-bound) and [Theorem 1](03-main.md#31-the-main-theorem) (section 6.9).

By [Property 1 of chapter 5](05-machine.md#52-one-step-descent), it suffices to show the following two claims.

- There is no infinite sequence of executions in which each execution extends the previous execution by one step.
- $`\mathrm{ht}(\rho_0) \lt \mathrm{ord}(T_{V+3})`$.

The method is as follows.

- We assign an ordinal (an **evaluation**) to each configuration. The evaluation at level 0 strictly decreases at each step (sections 6.2 and 6.3).
- The evaluation at level $`k`$ reads a value of a type of rank smaller than $`k`$ only through one ordinal (its weight). If the evaluation at level $`k+1`$ is $`\alpha`$, then the evaluation at level $`k`$ is at most $`\omega^\alpha`$ (sections 6.4 and 6.5).
- The evaluation at level $`V+1`$ is at most $`\omega^{V+2}`$ (section 6.6). Hence the evaluation of $`c_D`$ at level 0 is smaller than the tower of $`\omega`$ of height $`V+3`$ (section 6.7).
- For the seeds of PrSS, $`\mathrm{ord}(T_h)`$ is at least the tower of $`\omega`$ of height $`h`$ (section 6.8).

This method does not use the machine of chapter 6 of the main guide. [Section 5.4 of chapter 5](05-machine.md#54-why-proposition-1-cannot-be-shown-by-the-method-of-the-main-guide) says that a method other than making the arguments visible through the ancestor relation is needed. This method is one such method. The form in which the bound goes from $`\alpha`$ to $`\omega^\alpha`$ is the same as that of the bound on heights when the cut rank is lowered by one in infinitary logic. This chapter does not use that result.

The whole proof is carried out in the metatheory (set theory).

## 6.1 Preliminaries on ordinals

The sum $`\alpha + \beta`$, the product $`\alpha \cdot \beta`$ and the power $`\omega^\alpha`$ of ordinals are the usual ones. Sum and product are not commutative. We write $`\omega_1`$ for the set of countable ordinals. The supremum of a countable family of elements of $`\omega_1`$ lies in $`\omega_1`$. The supremum of the empty family is 0.

**Definition 1 (towers).** For an ordinal $`\alpha`$ and a natural number $`j`$, let $`\mathrm{tw}_0(\alpha) := \alpha`$ and $`\mathrm{tw}_{j+1}(\alpha) := \omega^{\mathrm{tw}_j(\alpha)}`$. Let $`\tau(h) := \mathrm{tw}_h(1)`$.

**Example 1.** $`\tau(0) = 1`$, $`\tau(1) = \omega`$, $`\tau(2) = \omega^\omega`$ and $`\tau(3) = \omega^{\omega^\omega}`$. We computed these by hand from Definition 1.

**Fact 1.** Let $`\alpha, \beta, M, x, y`$ be ordinals, and let $`n`$ be a natural number.

1. If $`\alpha \le \beta`$, then $`\omega^\alpha \le \omega^\beta`$. If $`\alpha \lt \beta`$, then $`\omega^\alpha \lt \omega^\beta`$.
2. $`\omega^{M+1} = \omega^M \cdot \omega`$. If $`x, y \lt \omega^M \cdot \omega`$, then $`x + y \lt \omega^M \cdot \omega`$ and $`x \cdot n \lt \omega^M \cdot \omega`$.
3. If $`x \le \omega^M`$ and $`y \le \omega^M`$, then $`x + y + 1 \le \omega^{M+1}`$. In particular, if $`x \le \omega^M`$, then $`x + 1 \le \omega^{M+1}`$.
4. $`\omega^\alpha = \max(1, \sup_{\beta \lt \alpha} \omega^\beta \cdot \omega)`$.

**Proof.** Items 1, 2 and 4 are the definition of the power and its standard properties. The sum in 2: there are natural numbers $`n, m`$ with $`x \lt \omega^M \cdot n`$ and $`y \lt \omega^M \cdot m`$. Then $`x + y \lt \omega^M \cdot (n + m) \lt \omega^M \cdot \omega`$. For the product in 2, we use the sum $`n`$ times. 3: since $`x, y, 1 \le \omega^M \lt \omega^M \cdot \omega`$, item 2 gives $`x + y + 1 \lt \omega^{M+1}`$. $`\square`$

## 6.2 Evaluations

**Definition 2 (evaluation values).** For a type $`t`$, we define the set $`\mathcal S(t) := \omega_1 \times \mathcal F(t)`$ of **evaluation values** by recursion on $`\mathrm{rk}(t)`$.

- $`\mathcal F(t)`$ is the set of the following functions. Such a function assigns an element of $`\omega_1`$ to each $`p \in \mathrm{Par}(t)`$ and each sequence $`\vec a = [a_0, \ldots, a_{m-1}]`$ in which each $`a_i`$ is an element of $`\mathcal S(\mathrm{args}(t, p)(i))`$.
- By [Property 1 of chapter 4](04-calculus.md#41-types-and-ranks), the types in $`\mathrm{args}(t, p)`$ have ranks smaller than $`\mathrm{rk}(t)`$, so this recursion is well defined.
- For $`x = (\alpha, F) \in \mathcal S(t)`$, we call $`\mathrm{wt}(x) := \alpha`$ the **weight** of $`x`$. We write $`x(p, \vec a) := F(p, \vec a)`$, and we call $`F`$ the **action** of $`x`$.

For a context $`\Gamma`$, a sequence $`\sigma`$ in which each $`\sigma_i`$ is an element of $`\mathcal S(\Gamma(i))`$ is called an **evaluation sequence** of $`\Gamma`$. Let $`\mathrm{mw}(\sigma) := \max_i \mathrm{wt}(\sigma_i)`$, and let $`\mathrm{mw}([\,]) := 0`$. Let $`\sigma(\vec x) := [\sigma_{x_0}, \ldots, \sigma_{x_{m-1}}]`$.

Let $`\underline 0_t := (0, \text{constant } 0) \in \mathcal S(t)`$. Let $`\underline 0_\Gamma := [\underline 0_{\Gamma(0)}, \underline 0_{\Gamma(1)}, \ldots]`$.

Take a type $`t`$, a context $`\Delta`$, a family of functions $`F = (F_p)_{p \in \mathrm{Par}(t)}`$ and an evaluation sequence $`\vec b`$ of $`\Delta`$. Each $`F_p`$ assigns an element of $`\omega_1`$ to each evaluation sequence of $`\mathrm{args}(t, p) \frown \Delta`$. Then the following element is called a **closure**.

```math
\mathrm{clo}_t(F, \vec b) := \Bigl( \sup_{p \in \mathrm{Par}(t)} \bigl( F_p(\underline 0_{\mathrm{args}(t,p)} \frown \vec b) + 1 \bigr),\ (p, \vec a) \mapsto F_p(\vec a \frown \vec b) \Bigr) \in \mathcal S(t)
```

For a type $`\llcorner n \in P \lrcorner`$ of tokens, $`\mathrm{Par}`$ is empty, so the closure is always $`(0, \emptyset) = \underline 0_{\llcorner n \in P \lrcorner}`$.

**Definition 3 (evaluation at level $`k`$).** Let $`k`$ be a natural number. For $`\Gamma \vdash Q : d`$ and an evaluation sequence $`\sigma`$ of $`\Gamma`$, we define $`\mathrm{ev}_k(Q, \sigma) \in \omega_1`$ by recursion on the rules (1) to (5) that build $`Q`$. $`\mathrm{ev}_k(C, \cdot)`$ denotes the family $`(\sigma' \mapsto \mathrm{ev}_k(C_p, \sigma'))_p`$.

```math
\begin{aligned}
\mathrm{ev}_k(\mathtt{call}\ f\ p\ \vec x, \sigma) &:= \max(\mathrm{wt}(\sigma_f), \mathrm{mw}(\sigma(\vec x))) + 1 && (\mathrm{rk}(\Gamma(f)) \lt k), \cr
\mathrm{ev}_k(\mathtt{call}\ f\ p\ \vec x, \sigma) &:= \sigma_f(p, \sigma(\vec x)) + 1 && (\mathrm{rk}(\Gamma(f)) \ge k), \cr
\mathrm{ev}_k(\mathtt{alloc}\ t\ \vec y\ e\ C\ Q', \sigma) &:= \mathrm{ev}_k(Q', \sigma \frown [\mathrm{clo}_t(\mathrm{ev}_k(C, \cdot), \sigma(\vec y))]) + 1, \cr
\mathrm{ev}_k(\mathtt{allocBatch}\ (t_i, \vec y_i, e_i, C_i)_{i \lt n}\ g\ Q', \sigma) &:= \mathrm{ev}_k(Q', \sigma^{(n)}) + 1, \cr
\mathrm{ev}_k(\mathtt{first}\ (Q'_y)_y, \sigma) &:= \sup_{y \in \mathbb N} \bigl( \mathrm{ev}_k(Q'_y, \sigma \frown [\underline 0]) + 1 \bigr), \cr
\mathrm{ev}_k(\mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y, \sigma) &:= \sup_{y \in \mathbb N,\ R(y, x)} \bigl( \mathrm{ev}_k(Q'_y, \sigma \frown [\underline 0]) + 1 \bigr).
\end{aligned}
```

For $`\mathtt{allocBatch}`$, let $`\sigma^{(0)} := \sigma`$ and $`\sigma^{(i+1)} := \sigma^{(i)} \frown [\mathrm{clo}_{t_i}(\mathrm{ev}_k(C_i, \cdot), \sigma^{(i)}(\vec y_i))]`$. Each supremum is the supremum of a countable family, so the values lie in $`\omega_1`$.

**Definition 4 (evaluation of values and configurations).** For a value $`v = (\Delta, \vec w, g, C)`$ of a type $`s`$, let $`\mathrm{val}_k(v) := \mathrm{clo}_s(\mathrm{ev}_k(C, \cdot), \mathrm{val}_k(\vec w))`$. Here $`\mathrm{val}_k(\vec w) := [\mathrm{val}_k(w_0), \ldots]`$. This is a recursion on the inductive definition of values. For a configuration $`K = \langle Q, \varepsilon \rangle`$, let $`\mathrm{ev}_k(K) := \mathrm{ev}_k(Q, \mathrm{val}_k(\varepsilon))`$.

By the definition, $`\mathrm{val}_k(\mathbf 0) = \underline 0`$. Also $`\mathrm{val}_k(\varepsilon(\vec x)) = \mathrm{val}_k(\varepsilon)(\vec x)`$ and $`\mathrm{val}_k(\varepsilon \frown \varepsilon') = \mathrm{val}_k(\varepsilon) \frown \mathrm{val}_k(\varepsilon')`$ hold.

**Example 2.** We evaluate the value $`\mathit{id} = ([\,], [\,], 0, C)`$ with $`C_\ast = \mathtt{call}\ 1\ \ast\ [0]`$ of [Example 2 of chapter 4](04-calculus.md#42-programs-and-values). In the context $`[\llcorner 0 \in P \lrcorner, \llcorner \mathsf K\,(0 \in P) \lrcorner]`$, the type of variable 1 has rank 1. For an evaluation sequence $`[z, \kappa]`$, we have the following.

```math
\mathrm{ev}_0(C_\ast, [z, \kappa]) = \kappa(\ast, [z]) + 1, \qquad \mathrm{ev}_2(C_\ast, [z, \kappa]) = \max(\mathrm{wt}(\kappa), \mathrm{wt}(z)) + 1
```

The weight of $`\mathrm{val}_0(\mathit{id})`$ is $`\mathrm{ev}_0(C_\ast, [\underline 0, \underline 0]) + 1 = 2`$. We computed these by hand from Definitions 2 to 4.

## 6.3 The evaluation at level 0 decreases at each step

**Lemma 1.** If $`K \to K'`$, then $`\mathrm{ev}_0(K') \lt \mathrm{ev}_0(K)`$.

**Proof.** Let $`\sigma := \mathrm{val}_0(\varepsilon)`$. We check each command of [Definition 6 of chapter 4](04-calculus.md#42-programs-and-values). At level 0, every type satisfies $`\mathrm{rk} \ge 0`$, so $`\mathtt{call}`$ always uses the action.

- $`\mathtt{call}\ f\ p\ \vec x`$: Let $`\varepsilon_f = (\Delta, \vec w, g, C)`$. Then $`\mathrm{ev}_0(K) = \sigma_f(p, \sigma(\vec x)) + 1 = \mathrm{ev}_0(C_p, \sigma(\vec x) \frown \mathrm{val}_0(\vec w)) + 1 = \mathrm{ev}_0(K') + 1`$.
- $`\mathtt{alloc}`$: The evaluation of the new value is $`\mathrm{clo}_t(\mathrm{ev}_0(C, \cdot), \sigma(\vec y))`$, so $`\mathrm{ev}_0(K) = \mathrm{ev}_0(K') + 1`$. The same holds for $`\mathtt{allocBatch}`$.
- $`\mathtt{first}`$ and $`\mathtt{next}`$: For an answer $`y`$, since $`\mathrm{val}_0(\mathbf 0) = \underline 0`$, we have $`\mathrm{ev}_0(K') + 1 \le \mathrm{ev}_0(K)`$. $`\square`$

**Corollary 1.** There is no infinite sequence of executions in which each execution extends the previous execution by one step. If $`K`$ is the last configuration of an execution $`\rho`$, then $`\mathrm{ht}(\rho) \le \mathrm{ev}_0(K)`$. In particular, $`\mathrm{ht}(\rho_0) \le \mathrm{ev}_0(K_0)`$.

**Proof.** When an execution is extended by one step, the value of $`\mathrm{ev}_0`$ at the last configuration strictly decreases (Lemma 1). There is no infinite strictly decreasing sequence of ordinals. We show the inequality by induction along the recursion that defines $`\mathrm{ht}`$. Let $`K'`$ be the last configuration of an execution $`\rho'`$ that extends $`\rho`$ by one step. Then $`\mathrm{ht}(\rho') + 1 \le \mathrm{ev}_0(K') + 1 \le \mathrm{ev}_0(K)`$. $`\square`$

## 6.4 Shifts of weights

**Definition 5 (the shift relation).** For a natural number $`k`$ and $`\delta \in \omega_1`$, we define the relation $`\mathrm{Df}_{k,\delta}(x, x')`$ between $`x, x' \in \mathcal S(t)`$ by recursion on $`\mathrm{rk}(t)`$ as follows.

- If $`\mathrm{rk}(t) \lt k`$, then $`\mathrm{wt}(x) \le \delta + \mathrm{wt}(x')`$.
- If $`\mathrm{rk}(t) \ge k`$, then $`x(p, \vec a) \le \delta + x'(p, \vec a')`$ for every $`p \in \mathrm{Par}(t)`$ and all evaluation sequences $`\vec a, \vec a'`$ of $`\mathrm{args}(t, p)`$ that satisfy $`\mathrm{Df}_{k,\delta}(a_i, a'_i)`$ componentwise.

For evaluation sequences, $`\mathrm{Df}_{k,\delta}(\sigma, \sigma')`$ means that the relation holds componentwise. If $`\mathrm{Df}_{k,\delta}(x, x)`$ holds for every $`\delta`$, then $`x`$ is said to be **good at $`k`$**. An evaluation sequence is good at $`k`$ if each of its entries is good at $`k`$.

$`\delta`$ is added from the left. Addition of ordinals is not commutative, so this direction is needed.

**Lemma 2 (fundamental lemma).** If $`\mathrm{Df}_{k,\delta}(\sigma, \sigma')`$, then $`\mathrm{ev}_k(Q, \sigma) \le \delta + \mathrm{ev}_k(Q, \sigma')`$.

**Proof.** First we show the following claim on closures. Suppose that $`F_p(\vec a \frown \vec b) \le \delta + F'_p(\vec a' \frown \vec b')`$ for every $`p`$ and all $`\vec a, \vec a'`$ that satisfy $`\mathrm{Df}_{k,\delta}(\vec a, \vec a')`$. Then $`\mathrm{Df}_{k,\delta}(\mathrm{clo}_t(F, \vec b), \mathrm{clo}_t(F', \vec b'))`$. The condition on actions is the assumption itself. The condition on weights follows from $`\mathrm{Df}_{k,\delta}(\underline 0, \underline 0)`$ as follows.

```math
\sup_p \bigl( F_p(\underline 0 \frown \vec b) + 1 \bigr) \le \sup_p \bigl( \delta + F'_p(\underline 0 \frown \vec b') + 1 \bigr) \le \delta + \sup_p \bigl( F'_p(\underline 0 \frown \vec b') + 1 \bigr)
```

Next we show the lemma by induction on $`Q`$. Let $`t := \Gamma(f)`$.

- $`\mathtt{call}`$ with $`\mathrm{rk}(t) \lt k`$: The types in $`\mathrm{args}(t, p)`$ also have ranks smaller than $`k`$. Hence $`\mathrm{wt}(\sigma_f)`$ and $`\mathrm{mw}(\sigma(\vec x))`$ are at most $`\delta + \mathrm{wt}(\sigma'_f)`$ and $`\delta + \mathrm{mw}(\sigma'(\vec x))`$, respectively. The conclusion follows from $`(\delta + M) + 1 = \delta + (M + 1)`$.
- $`\mathtt{call}`$ with $`\mathrm{rk}(t) \ge k`$: This is exactly the condition on actions in $`\mathrm{Df}_{k,\delta}(\sigma_f, \sigma'_f)`$.
- $`\mathtt{alloc}`$ and $`\mathtt{allocBatch}`$: By the induction hypothesis for the bodies, the assumption of the claim on closures above holds. Hence the new evaluation values also satisfy $`\mathrm{Df}_{k,\delta}`$. We then use the induction hypothesis for the continuing program.
- $`\mathtt{first}`$ and $`\mathtt{next}`$: We use $`\mathrm{Df}_{k,\delta}(\underline 0, \underline 0)`$ and the same computation of suprema as in the condition on weights. $`\square`$

**Corollary 2.**

1. $`\underline 0_t`$ is good at $`k`$.
2. If $`\vec b`$ is good at $`k`$, then $`\mathrm{clo}_t(\mathrm{ev}_k(C, \cdot), \vec b)`$ is good at $`k`$.

**Proof.** 1 follows from the definition. For 2, we apply Lemma 2 to $`\vec a \frown \vec b`$ and $`\vec a' \frown \vec b`$, and we use the claim on closures. $`\square`$

**Lemma 3 (substitution).** Suppose that every type in a context $`\Theta`$ has rank smaller than $`k`$. Let $`\vec a`$ be an evaluation sequence of $`\Theta`$, let $`\vec b`$ be an evaluation sequence of $`\Delta`$ that is good at $`k`$, and suppose that $`\Theta \frown \Delta \vdash Q : d`$. Then the following holds.

```math
\mathrm{ev}_k(Q, \vec a \frown \vec b) \le \mathrm{mw}(\vec a) + \mathrm{ev}_k(Q, \underline 0_\Theta \frown \vec b)
```

**Proof.** Let $`\delta := \mathrm{mw}(\vec a)`$. The type of $`a_i`$ has rank smaller than $`k`$, so $`\mathrm{wt}(a_i) \le \delta = \delta + \mathrm{wt}(\underline 0)`$ gives $`\mathrm{Df}_{k,\delta}(a_i, \underline 0)`$. Since $`\vec b`$ is good, $`\mathrm{Df}_{k,\delta}(\vec b, \vec b)`$. We apply Lemma 2. $`\square`$

## 6.5 Lowering the level by one

**Definition 6 (the lowering relation).** For a natural number $`k`$, we define the relation $`\mathrm{Lw}_k(x, x')`$ between $`x, x' \in \mathcal S(t)`$ by recursion on $`\mathrm{rk}(t)`$ as follows. Here $`x`$ is an evaluation value on the side of level $`k`$, and $`x'`$ is an evaluation value on the side of level $`k+1`$.

- If $`\mathrm{rk}(t) \lt k`$, then $`\mathrm{wt}(x) \le \omega^{\mathrm{wt}(x')}`$.
- If $`\mathrm{rk}(t) = k`$, then $`x(p, \vec a) + 1 \le \omega^{\max(\mathrm{wt}(x'), \mathrm{mw}(\vec a')) + 1}`$ for every $`p`$ and all evaluation sequences $`\vec a, \vec a'`$ that satisfy $`\mathrm{Lw}_k`$ componentwise and for which $`\vec a`$ is good at $`k`$.
- If $`\mathrm{rk}(t) \gt k`$, then $`x(p, \vec a) \le \omega^{x'(p, \vec a')}`$ for the same $`p, \vec a, \vec a'`$.

For evaluation sequences, $`\mathrm{Lw}_k(\sigma, \sigma')`$ means that the relation holds componentwise.

$`\mathrm{Lw}_k(\underline 0_s, \underline 0_s)`$ holds for every type $`s`$. If $`\mathrm{rk}(s) \lt k`$, then $`0 \le \omega^0`$. If $`\mathrm{rk}(s) = k`$, then $`0 + 1 \le \omega \le \omega^{M+1}`$ for every ordinal $`M`$. If $`\mathrm{rk}(s) \gt k`$, then $`0 \le \omega^0`$.

When a type has rank $`k`$, level $`k`$ reads its values through their actions, and level $`k+1`$ reads them through their weights. The second condition connects these two readings.

**Lemma 4 (lowering lemma).** If $`\mathrm{Lw}_k(\sigma, \sigma')`$ and $`\sigma`$ is good at $`k`$, then the following holds.

```math
\mathrm{ev}_k(Q, \sigma) \le \omega^{\mathrm{ev}_{k+1}(Q, \sigma')}
```

**Proof.** By induction on $`Q`$. We use items 1 and 3 of Fact 1 many times.

For $`\mathtt{call}\ f\ p\ \vec x`$, let $`t := \Gamma(f)`$, $`\vec a := \sigma(\vec x)`$ and $`\vec a' := \sigma'(\vec x)`$.

- $`\mathrm{rk}(t) \lt k`$: The argument types also have ranks smaller than $`k`$. Let $`M := \max(\mathrm{wt}(\sigma'_f), \mathrm{mw}(\vec a'))`$. Then $`\mathrm{ev}_{k+1} = M + 1`$, and $`\mathrm{ev}_k = \max(\mathrm{wt}(\sigma_f), \mathrm{mw}(\vec a)) + 1 \le \omega^M + 1 \le \omega^{M+1}`$.
- $`\mathrm{rk}(t) = k`$: $`\mathrm{ev}_k = \sigma_f(p, \vec a) + 1`$ and $`\mathrm{ev}_{k+1} = \max(\mathrm{wt}(\sigma'_f), \mathrm{mw}(\vec a')) + 1`$. This is exactly the second condition of Definition 6.
- $`\mathrm{rk}(t) \gt k`$: $`\mathrm{ev}_k = \sigma_f(p, \vec a) + 1 \le \omega^{\sigma'_f(p, \vec a')} + 1 \le \omega^{\sigma'_f(p, \vec a') + 1} = \omega^{\mathrm{ev}_{k+1}}`$.

For $`\mathtt{alloc}\ t\ \vec y\ e\ C\ Q'`$, let $`\vec b := \sigma(\vec y)`$, $`\vec b' := \sigma'(\vec y)`$, $`x := \mathrm{clo}_t(\mathrm{ev}_k(C, \cdot), \vec b)`$ and $`x' := \mathrm{clo}_t(\mathrm{ev}_{k+1}(C, \cdot), \vec b')`$. By Corollary 2, $`x`$ is good at $`k`$. Once $`\mathrm{Lw}_k(x, x')`$ is shown, the conclusion follows from the induction hypothesis for $`Q'`$ and item 3 of Fact 1. Let $`m_p := \mathrm{ev}_{k+1}(C_p, \underline 0 \frown \vec b')`$. $`\underline 0`$ is good at $`k`$ (Corollary 2), and $`\mathrm{Lw}_k(\underline 0, \underline 0)`$ holds. Hence, by the induction hypothesis, $`\mathrm{ev}_k(C_p, \underline 0 \frown \vec b) \le \omega^{m_p}`$.

In the case $`\mathrm{rk}(t) \lt k`$, we have the following.

```math
\mathrm{wt}(x) = \sup_p \bigl( \mathrm{ev}_k(C_p, \underline 0 \frown \vec b) + 1 \bigr) \le \sup_p \omega^{m_p + 1} \le \omega^{\sup_p (m_p + 1)} = \omega^{\mathrm{wt}(x')}
```

The case $`\mathrm{rk}(t) = k`$: The types in $`\mathrm{args}(t, p)`$ have ranks smaller than $`k`$. Let $`M := \max(\mathrm{wt}(x'), \mathrm{mw}(\vec a'))`$. By Lemma 3, $`x(p, \vec a) = \mathrm{ev}_k(C_p, \vec a \frown \vec b) \le \mathrm{mw}(\vec a) + \omega^{m_p}`$. We have $`\mathrm{mw}(\vec a) \le \omega^{\mathrm{mw}(\vec a')} \le \omega^M`$, and $`m_p \lt \mathrm{wt}(x') \le M`$ gives $`\omega^{m_p} \le \omega^M`$. By item 3 of Fact 1, $`x(p, \vec a) + 1 \le \omega^{M+1}`$.

The case $`\mathrm{rk}(t) \gt k`$: By the induction hypothesis, $`x(p, \vec a) = \mathrm{ev}_k(C_p, \vec a \frown \vec b) \le \omega^{\mathrm{ev}_{k+1}(C_p, \vec a' \frown \vec b')} = \omega^{x'(p, \vec a')}`$.

For $`\mathtt{allocBatch}`$, we treat the new values one by one in the same way as for $`\mathtt{alloc}`$. For $`\mathtt{first}`$ and $`\mathtt{next}`$, the induction hypothesis can be used by $`\mathrm{Lw}_k(\underline 0, \underline 0)`$ and Corollary 2. We obtain the following.

```math
\sup_y \bigl( \mathrm{ev}_k(Q'_y, \sigma \frown [\underline 0]) + 1 \bigr) \le \sup_y \omega^{\mathrm{ev}_{k+1}(Q'_y, \sigma' \frown [\underline 0]) + 1} \le \omega^{\sup_y (\mathrm{ev}_{k+1}(Q'_y, \sigma' \frown [\underline 0]) + 1)}
```

$`\square`$

## 6.6 The evaluation at level $`V+1`$

**Lemma 5.** If $`\Gamma \vdash_V Q : d`$, then $`\mathrm{ev}_{V+1}(Q, \sigma) \le \mathrm{mw}(\sigma) + \omega^{d+1}`$ for every evaluation sequence $`\sigma`$ of $`\Gamma`$.

**Proof.** By induction on $`Q`$. Let $`\mu := \mathrm{mw}(\sigma)`$ and $`\beta := \omega^{d+1}`$.

The case of $`\mathtt{call}`$: By rule (1), $`\mathrm{rk}(\Gamma(f)) \le V \lt V + 1`$, so the weights are used. Hence $`\mathrm{ev}_{V+1} \le \mu + 1 \le \mu + \beta`$.

For the other commands, let the depth of $`Q`$ be $`d+1`$. We use the fact that the continuing program and the bodies have depth at most $`d`$. The bound to show is $`\mu + \omega^{d+2}`$.

The case of $`\mathtt{alloc}`$: The depth of the bodies is $`e \le d`$, and the depth of the continuing program is $`d`$. Since $`\mathrm{mw}(\underline 0 \frown \sigma(\vec y)) \le \mu`$, the weight of the new evaluation value $`x`$ is at most $`\mu + \beta + 1`$. Hence we have the following.

```math
\mathrm{ev}_{V+1} \le (\mu + (\beta + 1)) + \beta + 1 = \mu + (\beta + 1 + \beta + 1) \le \mu + \omega^{d+2}
```

The last inequality follows from item 2 of Fact 1.

The case of $`\mathtt{allocBatch}`$: The depth $`e_i`$ of each body is at most $`g \le d`$. Each time one new value is added, $`\mathrm{mw}`$ increases by at most $`\beta + 1`$. Hence $`\mathrm{mw}(\sigma^{(n)}) \le \mu + (\beta + 1) \cdot n`$, and $`\mathrm{ev}_{V+1} \le \mu + ((\beta + 1) \cdot n + \beta + 1)`$. By item 2 of Fact 1, this is at most $`\mu + \omega^{d+2}`$.

The case of $`\mathtt{first}`$ and $`\mathtt{next}`$: Since $`\mathrm{wt}(\underline 0) = 0`$, for each $`y`$ we have $`\mathrm{ev}_{V+1}(Q'_y, \sigma \frown [\underline 0]) + 1 \le \mu + \beta + 1 \le \mu + \omega^{d+2}`$. $`\square`$

## 6.7 The evaluation of $`c_D`$

**Theorem 1.** $`\mathrm{ev}_0(K_0) \lt \tau(V + 3)`$.

**Proof.** We have $`K_0 = \langle c_D, [\,] \rangle`$, and $`[\,] \vdash_V c_D : V + 1`$ by [Definition 9 of chapter 4](04-calculus.md#44-the-challenger). The empty evaluation sequence satisfies $`\mathrm{Lw}_k`$, and it is good at $`k`$. Applying Lemma 4 for $`k = V, V-1, \ldots, 0`$ in this order, we obtain the following.

```math
\mathrm{ev}_0(c_D, [\,]) \le \mathrm{tw}_{V+1}(\mathrm{ev}_{V+1}(c_D, [\,]))
```

By Lemma 5, $`\mathrm{ev}_{V+1}(c_D, [\,]) \le 0 + \omega^{V+2} \lt \omega^\omega = \tau(2)`$. By item 1 of Fact 1, $`\mathrm{tw}_{V+1}`$ is strictly increasing, so we have the following.

```math
\mathrm{ev}_0(K_0) \lt \mathrm{tw}_{V+1}(\tau(2)) = \tau(V + 3)
```

$`\square`$

## 6.8 A lower bound for the seeds of PrSS

**Definition 7.** For a sequence $`A = (a_0, \ldots, a_{\ell-1})`$, let $`\mathrm{sh}(A) := (0, a_0 + 1, \ldots, a_{\ell-1} + 1)`$. We write $`B^{\frown k}`$ for the concatenation of $`k`$ sequences that are all equal to a sequence $`B`$.

**Example 3.** $`\mathrm{sh}(()) = (0) = T_0`$, $`\mathrm{sh}(T_m) = T_{m+1}`$ and $`\mathrm{sh}((0,0)) = (0,1,1)`$. We computed these by hand from Definition 7.

**Lemma 6 (the shape of expansions).** Let $`A = (a_0, \ldots, a_c)`$ be a sequence of length $`c + 1`$.

1. $`A[0] = (a_0, \ldots, a_{c-1})`$. $`A[0]`$ is a prefix of $`A[n]`$.
2. If $`Y`$ is a sequence that starts with 0, then $`(X \frown Y)[n] = X \frown Y[n]`$ for every sequence $`X`$.
3. If index $`c`$ has no parent, then $`\mathrm{sh}(A)[n] = \mathrm{sh}(A[n])^{\frown (n+1)}`$. If it has a parent, then $`\mathrm{sh}(A)[n] = \mathrm{sh}(A[n])`$.
4. If index $`c`$ has a parent $`b`$, then for the bad part $`B_0`$, $`A[n+2] = A[n] \frown B_0 \frown B_0`$, and $`A[n+2]`$ is longer than $`A`$.
5. If $`Y`$ starts with 0 and $`Y[n] \ne ()`$, then $`Y[n]`$ also starts with 0.

**Proof.** We check these from [Definition 3 of chapter 1](01-prss.md#11-sequences-and-expansion).

1. If there is no parent, this is the definition. If there is a parent $`b`$, then $`A[0] = G\,B_0 = (a_0, \ldots, a_{c-1})`$ and $`A[n] = G\,B_0 \cdots B_n`$.
2. We look at the parents in $`X \frown Y`$ of the terms of $`Y`$. For a term with a positive value, the first term 0 of $`Y`$ is a candidate, so the largest candidate lies in $`Y`$. A term with value 0 has no candidate. Hence the parent of the last term is its parent in $`Y`$ shifted by the length of $`X`$. The only change is that $`X`$ is put before the good part.
3. The last index $`c + 1`$ of $`\mathrm{sh}(A)`$ has the value $`a_c + 1`$. Index 0 (value 0) is always a candidate, and index $`j + 1`$ is a candidate if and only if $`a_j \lt a_c`$. Hence the parent is $`b + 1`$ if $`c`$ has a parent $`b`$, and 0 otherwise. If the parent is 0, then the good part is $`()`$ and the bad part is $`\mathrm{sh}((a_0, \ldots, a_{c-1})) = \mathrm{sh}(A[n])`$. If the parent is $`b + 1`$, then the good part and the bad part are those of $`A`$ with $`\mathrm{sh}`$ applied.
4. $`A[n+2] = G\,B_0^{\frown (n+3)}`$. Its length is $`b + (n+3)(c-b) \ge c + 2(c - b) \ge c + 2`$.
5. By 1, $`Y[0] = (a_0, \ldots, a_{c-1})`$ is a prefix of $`Y[n]`$. If $`c \ge 1`$, it starts with 0. If $`c = 0`$, then $`Y = (0)`$ and $`Y[n] = ()`$. $`\square`$

**Lemma 7.** Let $`A \in \mathcal G`$.

1. If $`A[n] \ne A`$, then $`A[n] \lt A`$ and $`\mathrm{ord}(A[n]) \lt \mathrm{ord}(A)`$. For every $`n`$, $`\mathrm{ord}(A[n]) \le \mathrm{ord}(A)`$.
2. Every prefix of $`A`$ is in $`\mathcal G`$. A proper prefix $`X`$ satisfies $`X \lt A`$.
3. If $`\beta \lt \mathrm{ord}(A)`$, then there is an $`n`$ with $`A[n] \ne A`$ and $`\beta \le \mathrm{ord}(A[n])`$.
4. $`\mathrm{ord}(()) = 0`$. If $`A \ne ()`$, then $`\mathrm{ord}(A) \ge 1`$.

**Proof.** 1 follows from the definition. 2 follows by applying item 1 of Lemma 6 repeatedly. 3: $`\mathrm{ord}(A)`$ is the order type of the initial segment below $`A`$, so there is a $`Z \lt A`$ with $`\beta = \mathrm{ord}(Z)`$. Let $`A \to A[n]`$ be the first step of a sequence of one-step expansions from $`A`$ to $`Z`$. Then $`Z = A[n]`$ or $`Z \lt A[n]`$. 4: since $`()[n] = ()`$, there is no element below $`()`$. If $`A \ne ()`$, then $`() \lt A`$ by 2. $`\square`$

**Lemma 8 (concatenation).** Let $`Y \in \mathcal G`$ start with 0, and suppose that $`X \frown Y \in \mathcal G`$. Then $`\mathrm{ord}(X) + \mathrm{ord}(Y) \le \mathrm{ord}(X \frown Y)`$. By item 2 of Lemma 7, $`X`$ is in $`\mathcal G`$, so $`\mathrm{ord}(X)`$ is defined.

**Proof.** By induction on $`Y`$ along $`\lt`$. If $`\mathrm{ord}(Y) = 0`$, the claim follows from item 2 of Lemma 7. Otherwise, it suffices to show $`\mathrm{ord}(X) + \beta \lt \mathrm{ord}(X \frown Y)`$ for every $`\beta \lt \mathrm{ord}(Y)`$. Take the $`n`$ of item 3 of Lemma 7. By item 2 of Lemma 6, $`(X \frown Y)[n] = X \frown Y[n] \ne X \frown Y`$.

- If $`Y[n] = ()`$, then $`\beta \le \mathrm{ord}(()) = 0`$, and $`\mathrm{ord}(X) = \mathrm{ord}((X \frown Y)[n]) \lt \mathrm{ord}(X \frown Y)`$.
- Otherwise, $`Y[n]`$ starts with 0 (item 5 of Lemma 6). By the induction hypothesis, $`\mathrm{ord}(X) + \beta \le \mathrm{ord}(X) + \mathrm{ord}(Y[n]) \le \mathrm{ord}(X \frown Y[n]) \lt \mathrm{ord}(X \frown Y)`$. $`\square`$

**Corollary 3.** If $`Z \in \mathcal G`$ starts with 0 and $`Z^{\frown k} \in \mathcal G`$ ($`k \ge 1`$), then $`\mathrm{ord}(Z) \cdot k \le \mathrm{ord}(Z^{\frown k})`$.

**Proof.** By induction on $`k`$, applying Lemma 8 to $`X = Z^{\frown (k-1)}`$ and $`Y = Z`$. By item 2 of Lemma 7, $`Z^{\frown (k-1)}`$ is in $`\mathcal G`$. $`\square`$

**Lemma 9.** If $`A \in \mathcal G`$ and $`\mathrm{sh}(A) \in \mathcal G`$, then $`\omega^{\mathrm{ord}(A)} \le \mathrm{ord}(\mathrm{sh}(A))`$.

**Proof.** By induction on $`A`$ along $`\lt`$. By item 4 of Fact 1, it suffices to show $`\mathrm{ord}(\mathrm{sh}(A)) \ge 1`$ (item 4 of Lemma 7) and $`\omega^\beta \cdot m \le \mathrm{ord}(\mathrm{sh}(A))`$ for every $`\beta \lt \mathrm{ord}(A)`$ and every natural number $`m`$. Take the $`n`$ of item 3 of Lemma 7. Since $`A[n] \ne A`$, we have $`A \ne ()`$. Let $`c`$ be the last index of $`A`$.

The case where $`c`$ has no parent: For every $`n'`$, $`A[n'] = A' := (a_0, \ldots, a_{c-1})`$. By item 3 of Lemma 6, $`\mathrm{sh}(A)[0] = \mathrm{sh}(A')`$ and $`\mathrm{sh}(A)[m] = \mathrm{sh}(A')^{\frown (m+1)}`$ are in $`\mathcal G`$. By the induction hypothesis, Corollary 3 and item 1 of Lemma 7, we have the following.

```math
\omega^\beta \cdot m \le \omega^{\mathrm{ord}(A')} \cdot (m + 1) \le \mathrm{ord}(\mathrm{sh}(A')) \cdot (m + 1) \le \mathrm{ord}(\mathrm{sh}(A)[m]) \le \mathrm{ord}(\mathrm{sh}(A))
```

The case where $`c`$ has a parent: By item 4 of Lemma 6, $`A[n+2]`$ is longer than $`A`$, so $`A[n+2] \ne A`$. $`A[n]`$ is a proper prefix of $`A[n+2]`$, so $`A[n] \lt A[n+2]`$. By item 3 of Lemma 6, $`\mathrm{sh}(A[n+2]) = \mathrm{sh}(A)[n+2] \in \mathcal G`$. By the induction hypothesis and Fact 1, we have the following.

```math
\omega^\beta \cdot m \le \omega^{\mathrm{ord}(A[n])} \cdot \omega \le \omega^{\mathrm{ord}(A[n+2])} \le \mathrm{ord}(\mathrm{sh}(A[n+2])) = \mathrm{ord}(\mathrm{sh}(A)[n+2]) \le \mathrm{ord}(\mathrm{sh}(A))
```

$`\square`$

**Theorem 2.** For every $`h`$, $`\tau(h) \le \mathrm{ord}(T_h)`$.

**Proof.** By induction on $`h`$. Since $`T_0 = (0) \ne ()`$, we have $`\mathrm{ord}(T_0) \ge 1 = \tau(0)`$. Since $`\mathrm{sh}(T_h) = T_{h+1}`$, Lemma 9 gives $`\mathrm{ord}(T_{h+1}) \ge \omega^{\mathrm{ord}(T_h)} \ge \omega^{\tau(h)} = \tau(h+1)`$. $`\square`$

This chapter shows only the lower bound. Whether $`\mathrm{ord}(T_h) = \tau(h)`$ holds is not treated here.

## 6.9 Proposition 1

**Theorem 3.** For every presentation $`\varphi`$ and every derivation $`D`$ of $`\mathrm{Min}(\varphi)`$ from PA, $`c_D`$ satisfies Proposition 1 with $`h := V + 3`$.

**Proof.** By Corollary 1, there is no infinite sequence of executions in which each execution extends the previous execution by one step. By Corollary 1, Theorem 1 and Theorem 2, the following holds.

```math
\mathrm{ht}(\rho_0) \le \mathrm{ev}_0(K_0) \lt \tau(V + 3) \le \mathrm{ord}(T_{V+3})
```

By the direction 2 ⇒ 1 of [Property 1 of chapter 5](05-machine.md#52-one-step-descent), Proposition 1 holds. $`\square`$

**Corollary 4.** [Theorem 2 of chapter 3](03-main.md#33-shape-of-the-prss-lower-bound) holds with $`h := V + 3`$.

**Proof.** By Theorem 3, $`c_D`$ satisfies Proposition 1 with $`h = V + 3`$. By [Theorem 1 of chapter 5](05-machine.md#53-ranking-and-embedding), the injection $`f`$ of Theorem 2 of chapter 3 exists. $`\square`$

## Use in this repository

| Used in | Results used |
|---|---|
| [3 Main theorem and the shape of the proof](03-main.md), Theorem 1, Theorem 2 and section 3.4 | Theorem 3, Corollary 4 |
| [5 Executions and embedding](05-machine.md), sections 5.2 and 5.4 | Theorem 3 (Proposition 1 holds with $`h = V + 3`$) |
| [README](../README.md), sections "What this document shows" and "Shape of the proof" | Theorem 3, Corollary 4 |
