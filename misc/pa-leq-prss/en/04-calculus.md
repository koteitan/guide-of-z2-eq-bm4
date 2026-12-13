[←← Root](../README.md) | [← Previous](03-main.md) | [English](04-calculus.md) | [Japanese](../ja/04-calculus.md) | [Next →](05-machine.md)

# 4. Turning derivations into programs

Prerequisites

| Chapter | Terms used here |
|---|---|
| [2 PA](02-pa.md) | language, axioms of PA, derivation, standard model $`\mathbb N_Y`$, $`\mathrm{Min}(\varphi)`$, presentation |
| [3 Main theorem and the shape of the proof](03-main.md) | Theorem 2 |
| [Main guide 5 BM4 lower bound 1](../../../1st/en/05-bm4-lower-calculus.md) | type, row, program, value, configuration, step, producer, challenger |

This chapter and chapter 5 prove [Theorem 2 of chapter 3](03-main.md#33-shape-of-the-prss-lower-bound). Fix a [presentation](02-pa.md#24-the-minimum-principle-and-presentations) $`\varphi`$ and a derivation $`D : \mathrm{PA} \vdash \mathrm{Min}(\varphi)`$ of its minimum principle. Let $`R := \prec_\varphi`$.

This chapter is [chapter 5 of the main guide](../../../1st/en/05-bm4-lower-calculus.md) with the parts about sets removed. The differences are as follows.

- PA has no extensionality, so section 5.1 of the main guide (removing extensionality) is not needed.
- The $`P`$ in an atomic type $`\llcorner n \in P \lrcorner`$ is always the predicate symbol $`P`$. The types of quantifiers range only over numbers.
- There are no mark types. There are no commands $`\mathtt{fresh}`$, $`\mathtt{pack}`$ and $`\mathtt{unpack}`$.
- Induction is a schema with one instance for each formula. The values that the program for induction passes are not tokens. They are values of the reading of the induction formula.
- The number that the main guide calls the **row** $`\mathrm{row}(t)`$ of a type is called here the **rank** $`\mathrm{rk}(t)`$ of the type. In the main guide, this number becomes the index of a row of a BM4 array. A sequence of PrSS has one row, so here we do not call this number a row.
- Where the main guide writes $`B`$ for a family of bodies, we write $`C`$. $`B`$ is used for bad parts in chapter 1.

## 4.1 Types and ranks

**Definition 1 (types and ranks).** We define **types** and a function $`\mathrm{rk}`$ from types to natural numbers at the same time. We call $`\mathrm{rk}(t)`$ the **rank** of a type $`t`$. Types are built by the following six rules. When we write out a type, we enclose the whole of it in $`\llcorner \cdots \lrcorner`$ to distinguish it from a formula.

1. $`\llcorner \bot \lrcorner`$ is a type.
2. For a number $`n`$, $`\llcorner n \in P \lrcorner`$ is a type.
3. For numbers $`m, n`$, $`\llcorner m = n \lrcorner`$ is a type.
4. For a type $`t`$, $`\llcorner \mathsf K \, t \lrcorner`$ is a type.
5. For types $`t, u`$, $`\llcorner \mathsf P(t, u) \lrcorner`$ is a type.
6. Assign a type $`t(p)`$ to each number $`p`$. Assume that $`\mathrm{rk}(t(p))`$ does not depend on $`p`$. Then we write this assignment as $`\llcorner \forall x \, t(x) \lrcorner`$, and it is a type.

Only what these rules build is a type. The function $`\mathrm{rk}`$ satisfies the following equations, where $`\mathrm{ar}(r, s) := \max(r, s+1) + 1`$.

```math
\begin{aligned}
\mathrm{rk}(\llcorner \bot \lrcorner) &= 0, \cr
\mathrm{rk}(\llcorner n \in P \lrcorner) &= 0, \cr
\mathrm{rk}(\llcorner m = n \lrcorner) &= 0, \cr
\mathrm{rk}(\llcorner \mathsf K \, t \lrcorner) &= \mathrm{rk}(t) + 1, \cr
\mathrm{rk}(\llcorner \mathsf P(t, u) \lrcorner) &= \mathrm{ar}(\mathrm{rk}(t), \mathrm{rk}(u)), \cr
\mathrm{rk}(\llcorner \forall x \, t(x) \lrcorner) &= \mathrm{rk}(t(p)) + 2.
\end{aligned}
```

In the last equation, $`p`$ is any number. Types of the forms $`\llcorner n \in P \lrcorner`$ and $`\llcorner m = n \lrcorner`$ are called **atoms**. $`\mathsf K`$ and $`\mathsf P`$ are symbols for rules 4 and 5. $`\mathsf P`$ is a symbol different from the predicate symbol $`P`$. When a letter that stands for a type is written inside $`\llcorner \cdots \lrcorner`$, the type it stands for is put in its place. In rules 2 and 3, $`m, n`$ are not variables. They are numbers themselves.

**Definition 2 (parameters and argument types).** For a type $`t`$, we define the set $`\mathrm{Par}(t)`$ of **parameters** and, for $`p \in \mathrm{Par}(t)`$, the sequence $`\mathrm{args}(t, p)`$ of **argument types** by the following equations. $`\ast`$ is one fixed symbol, and $`[\,]`$ is the empty sequence.

```math
\begin{aligned}
\mathrm{Par}(\llcorner \bot \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \bot \lrcorner, \ast) &= [\,], \cr
\mathrm{Par}(\llcorner \mathsf K\,u \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \mathsf K\,u \lrcorner, \ast) &= [u], \cr
\mathrm{Par}(\llcorner \mathsf P(t, u) \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \mathsf P(t, u) \lrcorner, \ast) &= [t, \llcorner \mathsf K\,u \lrcorner], \cr
\mathrm{Par}(\llcorner \forall x \, t(x) \lrcorner) &= \mathbb N, & \mathrm{args}(\llcorner \forall x \, t(x) \lrcorner, p) &= [\llcorner \mathsf K\,t(p) \lrcorner], \cr
\mathrm{Par}(\llcorner m = n \lrcorner) &= \{\ast \mid m \ne n\}, & \mathrm{args}(\llcorner m = n \lrcorner, \ast) &= [\,], \cr
\mathrm{Par}(\llcorner n \in P \lrcorner) &= \emptyset.
\end{aligned}
```

$`\{\ast \mid m \ne n\}`$ is $`\{\ast\}`$ if $`m \ne n`$, and $`\emptyset`$ if $`m = n`$.

**Property 1.** For a type $`t`$, $`p \in \mathrm{Par}(t)`$ and an entry $`s`$ of $`\mathrm{args}(t, p)`$, we have $`\mathrm{rk}(s) \lt \mathrm{rk}(t)`$.

**Proof.** As in [Property 2 of chapter 5 of the main guide](../../../1st/en/05-bm4-lower-calculus.md#52-types-and-rows), the equations of Definition 1 give $`\mathrm{rk}(\llcorner \mathsf K\,u \lrcorner) = \mathrm{rk}(u) + 1`$, $`\mathrm{rk}(\llcorner \mathsf P(t, u) \lrcorner) = \max(\mathrm{rk}(t), \mathrm{rk}(\llcorner \mathsf K\,u \lrcorner)) + 1`$ and $`\mathrm{rk}(\llcorner \forall x \, t(x) \lrcorner) = \mathrm{rk}(\llcorner \mathsf K\,t(p) \lrcorner) + 1`$. $`\square`$

**Definition 3 (reading of formulas).** For a formula $`A`$ and an assignment $`\eta`$ of numbers to its free variables, we define the type $`[\![A]\!]`$ as follows.

- $`[\![\bot]\!] = \llcorner \bot \lrcorner`$ and $`[\![\top]\!] = \llcorner \mathsf P(\bot, \bot) \lrcorner`$. An atomic formula $`t = u`$ or $`t \in P`$ is sent to the atom whose terms are evaluated to numbers by $`\eta`$.
- $`[\![\lnot A]\!] = \llcorner \mathsf P([\![A]\!], \bot) \lrcorner`$ and $`[\![A \to B]\!] = \llcorner \mathsf P([\![A]\!], [\![B]\!]) \lrcorner`$.
- $`[\![A \land B]\!] = \lnot (A \to \lnot B)`$ and $`[\![A \lor B]\!] = \lnot A \to \lnot\lnot B`$, where each right side stands for its reading. $`[\![A \leftrightarrow B]\!]`$ is the reading of the $`\land`$ of the two implications.
- $`[\![\forall x \, A]\!] = \llcorner \forall x \, [\![A]\!] \lrcorner`$ and $`[\![\exists x \, A]\!] = \lnot \forall x \, \lnot A`$, where the right side of the second equation stands for its reading.

$`\mathrm{rk}(A) := \mathrm{rk}([\![A]\!])`$ is called the **rank** of $`A`$. Atoms have rank 0, so $`\mathrm{rk}(A)`$ does not depend on the assignment.

**Example 1.** Let $`r := \mathrm{rk}(\varphi)`$. The ranks of the parts of $`\mathrm{Min}(\varphi)`$ are as follows.

| Formula | Rank |
|---|---|
| $`n \in P`$ | $`0`$ |
| $`\lnot\, y \in P`$ | $`2`$ |
| $`\exists n \, (n \in P)`$ | $`5`$ |
| $`\varphi(y, x) \to \lnot\, y \in P`$ | $`\max(r, 3) + 1`$ |
| $`\forall y \, (\varphi(y, x) \to \lnot\, y \in P)`$ | $`\max(r, 3) + 3`$ |
| $`x \in P \land \forall y \, (\cdots)`$ | $`\max(r, 3) + 7`$ |
| $`\exists x \, (\cdots)`$ | $`\max(r, 3) + 11`$ |
| $`\mathrm{Min}(\varphi)`$ | $`\max(r, 3) + 13`$ |

We computed this by hand from Definition 3. Unlike in [Example 2 of the main guide](../../../1st/en/05-bm4-lower-calculus.md#52-types-and-rows), there is no $`\forall X`$ at the end, so the rank of $`\mathrm{Min}(\varphi)`$ is smaller by 2.

## 4.2 Programs and values

The notation is the same as in the main guide. We write a finite sequence as $`[s_0, \ldots, s_{j-1}]`$. We write $`\Gamma \frown \Delta`$ for the sequence $`\Gamma`$ followed by $`\Delta`$. The **variables** of a sequence $`\Gamma`$ are its indices $`i`$, and $`\Gamma(i)`$ is the corresponding entry. For a sequence of variables $`\vec x`$, let $`\Gamma(\vec x) := [\Gamma(x_0), \ldots, \Gamma(x_{m-1})]`$. A finite sequence of types is called a **context**.

**Definition 4 (programs).** We define the relation $`\Gamma \vdash_V Q : d`$ between a natural number $`V`$ (the **rank bound**), a context $`\Gamma`$, a natural number $`d`$ (the **depth**) and a **program** $`Q`$ inductively by the rules (1) to (5) below. When $`V`$ is fixed, we write $`\vdash`$ for $`\vdash_V`$. If all premises above the line hold, then the statement below the line holds. A premise followed by $`(p \in S)`$ is required for every $`p`$ in $`S`$. The first word of a program is called its **command**.

(1) $`\mathtt{call}`$:

```math
\frac{\Gamma(f) = t \qquad \mathrm{rk}(t) \le V \qquad p \in \mathrm{Par}(t) \qquad \Gamma(\vec x) = \mathrm{args}(t, p)}{\Gamma \vdash \mathtt{call}\ f\ p\ \vec x : d}
```

(2) $`\mathtt{alloc}`$: Let $`t`$ be a type that is not of the form $`\llcorner n \in P \lrcorner`$, and let $`C = (C_p)_{p \in \mathrm{Par}(t)}`$.

```math
\frac{\mathrm{rk}(t) \le V \qquad \Gamma(\vec y) = \Delta \qquad e \le d \qquad \mathrm{args}(t, p) \frown \Delta \vdash C_p : e \ \ (p \in \mathrm{Par}(t)) \qquad \Gamma \frown [t] \vdash Q' : d}{\Gamma \vdash \mathtt{alloc}\ t\ \vec y\ e\ C\ Q' : d + 1}
```

(3) $`\mathtt{allocBatch}`$: Let each $`t_i`$ be a type that is not of the form $`\llcorner n \in P \lrcorner`$, and let $`C_i = (C_{i,p})_{p \in \mathrm{Par}(t_i)}`$. Let $`\Gamma_0 := \Gamma`$ and $`\Gamma_{i+1} := \Gamma_i \frown [t_i]`$.

```math
\frac{\begin{gathered} g \le d \qquad \Gamma_n \vdash Q' : g \qquad \mathrm{rk}(t_i) \le V \ \ (i \lt n) \qquad \Gamma_i(\vec y_i) = \Delta_i \ \ (i \lt n) \cr e_i \le g \ \ (i \lt n) \qquad \mathrm{args}(t_i, p) \frown \Delta_i \vdash C_{i,p} : e_i \ \ (i \lt n,\ p \in \mathrm{Par}(t_i)) \end{gathered}}{\Gamma \vdash \mathtt{allocBatch}\ (t_i, \vec y_i, e_i, C_i)_{i \lt n}\ g\ Q' : d + 1}
```

(4) $`\mathtt{first}`$ and (5) $`\mathtt{next}`$:

```math
\frac{\Gamma \frown [\llcorner y \in P \lrcorner] \vdash Q'_y : d \ \ (y \in \mathbb N)}{\Gamma \vdash \mathtt{first}\ (Q'_y)_y : d + 1}
```

```math
\frac{\Gamma(\mathit{tok}) = \llcorner x \in P \lrcorner \qquad \Gamma \frown [\llcorner y \in P \lrcorner] \vdash Q'_y : d \ \ (y \in \mathbb N,\ R(y, x))}{\Gamma \vdash \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y : d + 1}
```

**Definition 5 (values).** We define a **value** of a type $`s`$ inductively as a tuple of the following form that satisfies the conditions below.

```math
(\Delta, \vec w, g, C), \qquad C = (C_p)_{p \in \mathrm{Par}(s)}
```

- $`\Delta`$ is a context, and $`\vec w = [w_0, \ldots, w_{j-1}]`$ is a sequence in which each $`w_i`$ is a value of $`\Delta(i)`$. We call $`\vec w`$ the **captured values**.
- $`g`$ is a natural number. We call $`g`$ the **saved depth**.
- For each $`p \in \mathrm{Par}(s)`$, we have $`\mathrm{args}(s, p) \frown \Delta \vdash C_p : g`$. We call $`C_p`$ a **body**.

A value of a type $`\llcorner n \in P \lrcorner`$ is called a **token**, and a value of a type $`\llcorner \mathsf K\,t \lrcorner`$ is called a **continuation** of $`t`$. The tuple $`\mathbf 0 := ([\,], [\,], 0, \emptyset)`$ is a value of every type $`\llcorner n \in P \lrcorner`$.

**Definition 6 (configurations and steps).** A **configuration** is a pair $`\langle Q, \varepsilon \rangle`$, where $`\Gamma \vdash Q : d`$ for some context $`\Gamma`$ and some $`d`$, and $`\varepsilon`$ is a sequence in which each $`\varepsilon_i`$ is a value of $`\Gamma(i)`$. We call $`\Gamma`$ the context of the configuration. Let $`\varepsilon(\vec x) := [\varepsilon_{x_0}, \ldots, \varepsilon_{x_{m-1}}]`$. We define the relation $`\to`$ (one **step**) between configurations for each command as follows.

```math
\begin{aligned}
\langle \mathtt{call}\ f\ p\ \vec x, \varepsilon \rangle &\to \langle C_p, \varepsilon(\vec x) \frown \vec w \rangle && (\varepsilon_f = (\Delta, \vec w, g, C)), \cr
\langle \mathtt{alloc}\ t\ \vec y\ e\ C\ Q', \varepsilon \rangle &\to \langle Q', \varepsilon \frown [(\Gamma(\vec y), \varepsilon(\vec y), e, C)] \rangle, \cr
\langle \mathtt{allocBatch}\ (t_i, \vec y_i, e_i, C_i)_{i \lt n}\ g\ Q', \varepsilon \rangle &\to \langle Q', \varepsilon^{(n)} \rangle && (\varepsilon^{(0)} := \varepsilon,\ \varepsilon^{(i+1)} := \varepsilon^{(i)} \frown [(\Gamma_i(\vec y_i), \varepsilon^{(i)}(\vec y_i), e_i, C_i)]), \cr
\langle \mathtt{first}\ (Q'_y)_y, \varepsilon \rangle &\to \langle Q'_y, \varepsilon \frown [\mathbf 0] \rangle && (y \in \mathbb N), \cr
\langle \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y, \varepsilon \rangle &\to \langle Q'_y, \varepsilon \frown [\mathbf 0] \rangle && (y \in \mathbb N,\ R(y, x)).
\end{aligned}
```

The parentheses on the right are the conditions for the step. For $`\mathtt{first}`$ and $`\mathtt{next}`$, there is one step for each $`y`$ that satisfies the condition. What chooses this $`y`$ is called the **oracle**, and $`y`$ is called the **answer** of the oracle. The context of the configuration after one step is as follows for each command.

- $`\mathtt{call}`$: $`\mathrm{args}(t, p) \frown \Delta`$. Here $`t = \Gamma(f)`$, and $`\Delta`$ is the context of the called value.
- $`\mathtt{alloc}`$: $`\Gamma \frown [t]`$. $`\mathtt{allocBatch}`$: $`\Gamma_n`$.
- $`\mathtt{first}`$, $`\mathtt{next}`$: $`\Gamma \frown [\llcorner y \in P \lrcorner]`$.

**Property 2.**

1. If $`\langle Q, \varepsilon \rangle`$ is a configuration and $`\langle Q, \varepsilon \rangle \to \langle Q', \varepsilon' \rangle`$, then $`\langle Q', \varepsilon' \rangle`$ is also a configuration, with the context written above.
2. Rule (1) has no premise for a continuing program. Hence, after a step of $`\mathtt{call}`$, the program of the configuration is the body of the called value. The rest of the calling program remains nowhere.
3. A configuration $`\langle Q, \varepsilon \rangle`$ has no step only when $`Q = \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y`$ and no $`y`$ satisfies $`R(y, x)`$.
4. If $`\Gamma \vdash Q : d`$, then in a sequence of steps from $`\langle Q, \varepsilon \rangle`$, at most $`d`$ steps of other commands come before the first step of $`\mathtt{call}`$.

**Proof.** This is the proof of [Property 3 of chapter 5 of the main guide](../../../1st/en/05-bm4-lower-calculus.md#53-programs-and-values) with the cases of $`\mathtt{fresh}`$, $`\mathtt{pack}`$ and $`\mathtt{unpack}`$ removed. For 1, we check each command. For example, for $`\mathtt{call}`$, $`\varepsilon_f = (\Delta, \vec w, g, C)`$ is a value of $`t = \Gamma(f)`$, so $`\mathrm{args}(t, p) \frown \Delta \vdash C_p : g`$. Each entry of $`\varepsilon(\vec x) \frown \vec w`$ is a value of the corresponding entry of $`\Gamma(\vec x) \frown \Delta = \mathrm{args}(t, p) \frown \Delta`$. For 3, the condition for $`\mathtt{call}`$ always holds, since $`\varepsilon_f`$ is a value of $`\Gamma(f)`$. An answer for $`\mathtt{first}`$ always exists. For 4, in rules (2) to (5), the depth below the line is $`d + 1`$, and the depth of the continuing program is at most $`d`$. $`\square`$

By item 2 of Property 2, a value does not return an answer to its caller. It passes the answer by calling a continuation that it received as an argument. This style of writing is called **continuation-passing style** (CPS).

**Example 2.** We make one value of the type $`t := \llcorner \mathsf P(0 \in P, 0 \in P) \lrcorner`$. Let $`V \ge 1`$. By Definition 2, $`\mathrm{args}(t, \ast) = [\llcorner 0 \in P \lrcorner, \llcorner \mathsf K\,(0 \in P) \lrcorner]`$.

```math
\mathit{id} := ([\,], [\,], 0, C), \qquad C_\ast := \mathtt{call}\ 1\ \ast\ [0]
```

In the context $`[\llcorner 0 \in P \lrcorner, \llcorner \mathsf K\,(0 \in P) \lrcorner]`$, the type of variable 1 has rank 1, and the argument types for its parameter $`\ast`$ are $`[\llcorner 0 \in P \lrcorner]`$. Hence, by rule (1), $`C_\ast`$ is a program of depth 0, and $`\mathit{id}`$ is a value of $`t`$. When it is called with a token $`z`$ and a continuation $`\kappa = (\Delta, \vec w, g, C')`$, it proceeds as follows by Definition 6.

```math
\langle C_\ast, [z, \kappa] \rangle \to \langle C'_\ast, [z] \frown \vec w \rangle
```

That is, $`\mathit{id}`$ passes the token $`z`$ unchanged to $`\kappa`$. $`\mathit{id}`$ is evidence for $`0 \in P \to 0 \in P`$. We checked this by hand from Definitions 4 to 6.

## 4.3 Compiling derivations

**Definition 7 (producers).** A **producer** of a formula $`A`$ is a pair of a natural number $`N`$ and the following family of programs. For each $`V, d \ge N`$, each assignment $`\eta`$ to the free variables, each context $`\Gamma`$, and each variable $`k`$ with $`\Gamma(k) = \llcorner \mathsf K\,[\![A]\!] \lrcorner`$, there is a program $`Q`$ with $`\Gamma \vdash_V Q : d`$. $`Q`$ passes a value of $`[\![A]\!]`$ to $`k`$. It may, however, call other values on the way. $`N`$ is called the **upper bound** of the producer.

**Theorem 1 (compilation).** From a derivation $`D : \mathrm{PA} \vdash \sigma`$, one can build a producer $`\mathrm{comp}(D)`$ of $`\sigma`$. Its upper bound is determined by recursion on the tree of $`D`$.

**Proof sketch.** We build a producer for each rule of derivations. Modus ponens, generalization, substitution, strengthening and the logical axioms are the same as in [Theorem 1 of chapter 5 of the main guide](../../../1st/en/05-bm4-lower-calculus.md#54-compiling-derivations).

- **Modus ponens**: From a producer $`x`$ of $`A`$ and a producer $`f`$ of $`A \to B`$, we build a producer of $`B`$. With $`\mathtt{alloc}`$, we create a continuation $`\kappa`$ that receives a value $`g`$ of $`[\![A \to B]\!]`$. The body of $`\kappa`$ creates a continuation $`\kappa'`$ that receives a value $`u`$ of $`[\![A]\!]`$ and performs $`\mathtt{call}\ g\ \ast\ [u, k]`$. Then the body runs the program of $`x`$ with $`\kappa'`$. Finally, we run the program of $`f`$ with $`\kappa`$.
- **Generalization**: We create a value of $`\llcorner \forall x \, [\![A]\!] \lrcorner`$. When its body receives a number $`x`$, it runs the program of the premise with the assignment of $`x`$.
- **Substitution, strengthening**: The upper bound does not change. In strengthening, we assign one number to the variable that is removed.
- **Logical axioms**: They are given by fixed program templates. For example, for $`(\lnot A \to A) \to A`$, the program creates a value $`e : [\![\lnot A]\!]`$ that captures the current continuation. When $`e`$ receives a value $`u`$ of $`A`$, it discards its own continuation and passes $`u`$ to the captured continuation. For the substitution axiom of equality, we split cases in the metatheory by whether $`t = u`$.
- **Axioms 1 to 7**: For a type $`t`$ that does not contain the token type $`\llcorner n \in P \lrcorner`$, we build by recursion on the construction of $`t`$ a program that creates a value of $`t`$ if $`t`$ is true, and a program that receives a value of $`t`$ and discards it if it is false. The upper bound is $`3\,\mathrm{rk}(t) + 2`$. Axioms 1 to 7 are true in $`\mathbb N`$, so we use the first program.
- **Induction**: We create a value of the instance $`(\theta(0) \land \forall i \, (\theta(i) \to \theta(S i))) \to \forall n \, \theta(n)`$ for a formula $`\theta`$. The parameters are fixed by the assignment. Axiom 8 is the universal closure of this instance. We create the value of the closure by applying the method of generalization once for each parameter in $`\vec p`$. The body at a number $`n`$ creates $`n`$ continuations $`\kappa_0, \ldots, \kappa_{n-1}`$ with one $`\mathtt{allocBatch}`$.
  - $`\kappa_i`$ receives a value $`v`$ of $`[\![\theta(i)]\!]`$. It specializes the value of the induction step at $`i`$, applies the result to $`v`$, and passes the resulting value of $`[\![\theta(i+1)]\!]`$ to $`\kappa_{i+1}`$. $`\kappa_n`$ is the given continuation.
  - In $`\mathtt{allocBatch}`$, a value made later can capture values made earlier. Hence we make them in the order $`\kappa_{n-1}, \ldots, \kappa_0`$.
  - The depth of the body does not depend on $`n`$.
  - Unlike in the main guide, the values that $`\kappa_i`$ receives have rank $`\mathrm{rk}(\theta)`$. The ranks in the programs of $`\mathrm{comp}(D)`$ grow with the ranks of the formulas used in induction. $`\square`$

**[Explanation]** The reading $`[\![\cdot]\!]`$ is a double-negation translation. The axioms of classical logic are realized by capturing continuations. The only evidence for $`n \in P`$ is a token. Tokens cannot be called.

## 4.4 The challenger

**Definition 8 (the challenger).** The **challenger** is a continuation that receives a value $`\mu`$ of $`[\![\mathrm{Min}(\varphi)]\!]`$ and does the following.

1. With $`\mathtt{first}`$, it receives $`x_0`$ and a token of $`\llcorner x_0 \in P \lrcorner`$ from the oracle. With these it builds a value of $`\exists n \, (n \in P)`$ and passes it to $`\mu`$.
2. The proof sends back, for some $`x`$, a pair of a token of $`\llcorner x \in P \lrcorner`$ and a value $`\nu`$ of "$`x`$ is minimal". With $`\mathtt{next}\ R\ x`$, the challenger receives $`y`$ (with $`R(y, x)`$) and a token of $`\llcorner y \in P \lrcorner`$ from the oracle.
3. By $`R(y, x)`$, $`\varphi(y, x)`$ is true. It builds a value of $`[\![\varphi(y, x)]\!]`$ by the same method as for axioms 1 to 7. It specializes $`\nu`$ at $`y`$ and applies the result to that value, and it obtains a value of $`\lnot\, y \in P`$. It applies this value to the token of $`\llcorner y \in P \lrcorner`$ and reaches a value of $`\llcorner \bot \lrcorner`$.

The first stage of [Definition 9 of the main guide](../../../1st/en/05-bm4-lower-calculus.md#55-the-challenger) (specializing $`\mu`$ at $`X = P`$) is not needed. This is because $`\mathrm{Min}(\varphi)`$ is a sentence about $`P`$.

**Definition 9 (the rank bound and $`c_D`$).** We define $`V`$ by the same formula as in [Definition 10 of the main guide](../../../1st/en/05-bm4-lower-calculus.md#55-the-challenger).

```math
V := N(\mathrm{comp}(D)) + 3\,\mathrm{rk}(\varphi) + 2 + \mathrm{rk}(\varphi) + 64
```

We run the program of the producer $`\mathrm{comp}(D)`$ with the challenger as the continuation and with depth $`V`$. We combine this into one program $`c_D`$ with $`[\,] \vdash_V c_D : V + 1`$.

$`V`$ is determined by $`D`$ and $`\varphi`$ alone. It does not depend on the oracle's answers. $`c_D`$ uses $`\mathtt{first}`$ and $`\mathtt{next}`$ only inside the challenger. The relation of $`\mathtt{next}`$ is always $`R`$.

To keep answering the challenger's $`\mathtt{next}`$ is to keep claiming that $`P`$ is an infinite descending sequence of $`R`$. The proof of $`\mathrm{Min}(\varphi)`$ eventually claims a minimal element. Each time it does so, the challenger asks for a smaller element. In chapter 5, we assume that a descent of PrSS sequences can be assigned to this execution, and we build an embedding.

## Use in this repository

| Used in | Terms used |
|---|---|
| [5 Executions and embedding](05-machine.md) | type, rank, Property 1, program, value, configuration, step, context of a configuration, token, oracle, Property 2, challenger, $`V`$, $`c_D`$ |
| [6 Proof of the one-step descent](06-descent.md) | type, rank $`\mathrm{rk}`$, parameter, argument types, Property 1, context, program, rank bound $`V`$, depth, value, captured value, body, token, $`\mathbf 0`$, configuration, step, $`c_D`$ |
