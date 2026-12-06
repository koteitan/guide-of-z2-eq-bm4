[←← Root](../README.md) | [← Previous](04-main.md) | [English](05-bm4-lower-calculus.md) | [Japanese](../ja/05-bm4-lower-calculus.md) | [Next →](06-bm4-lower-machine.md)

# 5. BM4 lower bound 1: turning derivations into programs

Prerequisites

| Chapter | Terms used here |
|---|---|
| [2 Z₂](02-z2.md) | language, axioms of Z₂, logical axioms, derivation, standard model $`\mathbb N_2`$, $`\mathrm{Min}(\varphi)`$, presentation |
| [3 Well-ordering of BM4](03-bm4-wo.md) | the BM4 order |
| [4 Main theorem and the shape of the proof](04-main.md) | Theorem 2 |

Chapters 5 and 6 prove [Theorem 2 of chapter 4](04-main.md#43-shape-of-the-bm4-lower-bound) (the BM4 lower bound). Fix a [presentation](02-z2.md#25-the-minimum-principle-and-presentations) $`\varphi`$ and a [derivation](02-z2.md#23-proof-system) $`D : \mathrm{Z}_2 \vdash \mathrm{Min}(\varphi)`$ of its [minimum principle](02-z2.md#25-the-minimum-principle-and-presentations). The plan is as follows.

1. Turn $`D`$ into a typed program (this chapter).
2. Connect that program with an opponent that tries to refute $`\mathrm{Min}(\varphi)`$ (the challenger) (section 5.5 of this chapter).
3. Run the connected program on a machine. A state of the machine holds a BM4 array. At each step the array strictly decreases in the [BM4 order](03-bm4-wo.md#37-the-bm4-order-and-the-ordinal-of-bm4) (chapter 6).
4. From the decreasing arrays, build an order embedding of $`(\mathbb N, \prec_\varphi)`$ into BM4 (chapter 6).

All arguments of these two chapters take place in the [standard model](02-z2.md#24-models) $`\mathbb N_2`$. The set domain of $`\mathbb N_2`$ is the collection $`\mathcal P(\mathbb N)`$ of all subsets of $`\mathbb N`$ ([Definition 7 of chapter 2](02-z2.md#24-models)).

## 5.1 Removing extensionality

**Definition 1 (pointwise equality).** For set terms $`X, Y`$, let $`X \doteq Y := \forall n \, (n \in X \leftrightarrow n \in Y)`$. The **translation** $`A^{\doteq}`$ of a formula $`A`$ is the formula obtained by replacing every set equation $`X = Y`$ with $`X \doteq Y`$.

**Property 1.** If $`D : \mathrm{Z}_2 \vdash \sigma`$, then there is a derivation $`D' : \mathrm{Z}_2 \vdash \sigma^{\doteq}`$ that does not use the [axiom of extensionality](02-z2.md#22-axioms).

**Proof sketch.** Use induction on $`D`$.

- The translation of the axiom of extensionality is $`\forall X \, \forall Y \, (X \doteq Y \to X \doteq Y)`$. It is derivable by logic alone.
- The translation of the substitution axiom (E1) for set equations is derivable by induction on the construction of formulas, by transporting along $`\doteq`$.
- The translation of every other axiom is again an axiom of Z₂. The rules commute with the translation. $`\square`$

Since $`\varphi`$ is [arithmetical](02-z2.md#21-language), $`\mathrm{Min}(\varphi)`$ contains no set equation. Hence $`\mathrm{Min}(\varphi)^{\doteq} = \mathrm{Min}(\varphi)`$. So we may replace $`D`$ with a derivation that does not use extensionality.

## 5.2 Types and rows

In this chapter, we turn derivations of formulas into programs that create values. The logic side and the program side correspond as follows. The right column says where each item is defined.

| Logic side | Program side | Defined in |
|---|---|---|
| a formula $`A`$ | the type $`[\![A]\!]`$ | Definitions 2 and 4 |
| evidence for $`A`$ | a value of type $`[\![A]\!]`$ | Definition 6 |
| the list of assumptions available at that point | the context $`\Gamma`$ of a program (a sequence of variable types) | Definition 5 |
| a derivation of $`A`$ | a program that creates a value of type $`[\![A]\!]`$ (a producer) | Definition 8 and Theorem 1 |

A type describes the shape of the values that are evidence for a formula. This section defines only types. Values are defined in section 5.3.

Numbers and sets are together called **elements**. The **sort** of an element is either number or set.

**Definition 2 (types and rows).** We define **types** and a function $`\mathrm{row}`$ from types to natural numbers at the same time. We call $`\mathrm{row}(t)`$ the **row** of a type $`t`$. Types are built by the following six rules. When we write out a type, we enclose the whole of it in $`\llcorner \cdots \lrcorner`$ to distinguish it from a formula.

1. $`\llcorner \bot \lrcorner`$ is a type.
2. For a number $`n`$ and a set $`X`$, $`\llcorner n \in X \lrcorner`$ is a type.
3. For elements $`a, b`$ of the same sort, $`\llcorner a = b \lrcorner`$ is a type.
4. For a type $`t`$, $`\llcorner \mathsf K \, t \lrcorner`$ is a type.
5. For types $`t, u`$, $`\llcorner \mathsf P(t, u) \lrcorner`$ is a type.
6. Choose a sort. Assign a type $`t(p)`$ to each element $`p`$ of that sort. Assume that $`\mathrm{row}(t(p))`$ does not depend on $`p`$. Then we write this assignment as $`\llcorner \forall x \, t(x) \lrcorner`$, and it is a type. Here $`x`$ is a variable for elements of the chosen sort.

Only what these rules build is a type. The function $`\mathrm{row}`$ satisfies the following equations, where $`\mathrm{ar}(r, s) := \max(r, s+1) + 1`$.

```math
\begin{aligned}
\mathrm{row}(\llcorner \bot \lrcorner) &= 0, \cr
\mathrm{row}(\llcorner n \in X \lrcorner) &= 0, \cr
\mathrm{row}(\llcorner a = b \lrcorner) &= 0, \cr
\mathrm{row}(\llcorner \mathsf K \, t \lrcorner) &= \mathrm{row}(t) + 1, \cr
\mathrm{row}(\llcorner \mathsf P(t, u) \lrcorner) &= \mathrm{ar}(\mathrm{row}(t), \mathrm{row}(u)), \cr
\mathrm{row}(\llcorner \forall x \, t(x) \lrcorner) &= \mathrm{row}(t(p)) + 2.
\end{aligned}
```

In the last equation, $`p`$ is any element of the chosen sort. By rule 6, the right side does not depend on $`p`$. When rule 6 builds $`\llcorner \forall x \, t(x) \lrcorner`$, the row of each $`t(p)`$ is already determined.

Rules 4 to 6 build new types from types. $`\mathsf K`$ and $`\mathsf P`$ are symbols introduced for these rules. Inside $`\llcorner \cdots \lrcorner`$, the symbols $`\bot`$, $`\in`$, $`=`$ and $`\forall`$ are not symbols of formulas. They are symbols that build types. A letter that stands for a type, such as $`t`$ or $`u`$, is written without corners. When such a letter is written inside $`\llcorner \cdots \lrcorner`$, the type it stands for is put in its place. In rules 2 and 3, $`n, X, a, b`$ are not variables. They are elements themselves.

Types of the forms $`\llcorner n \in X \lrcorner`$ and $`\llcorner a = b \lrcorner`$ are called **atoms**.

For example, fix a set $`X`$ and assign the type $`\llcorner p \in X \lrcorner`$ to each number $`p`$. By rules 2, 6 and 4, $`\llcorner p \in X \lrcorner`$, $`\llcorner \forall x \, (x \in X) \lrcorner`$ and $`\llcorner \mathsf K\,(\forall x \, (x \in X)) \lrcorner`$ are types. Their rows are as follows.

```math
\begin{aligned}
\mathrm{row}(\llcorner p \in X \lrcorner) &= 0, \cr
\mathrm{row}(\llcorner \forall x \, (x \in X) \lrcorner) &= \mathrm{row}(\llcorner p \in X \lrcorner) + 2 = 2, \cr
\mathrm{row}(\llcorner \mathsf K\,(\forall x \, (x \in X)) \lrcorner) &= \mathrm{row}(\llcorner \forall x \, (x \in X) \lrcorner) + 1 = 3.
\end{aligned}
```

We computed this by hand from the equations of Definition 2.

**Definition 3 (parameters and argument types).** For a type $`t`$, we define the set $`\mathrm{Par}(t)`$ of **parameters** and, for $`p \in \mathrm{Par}(t)`$, the sequence $`\mathrm{args}(t, p)`$ of **argument types** by the following equations. $`\ast`$ is one fixed symbol, and $`[\,]`$ is the empty sequence. $`\mathrm{Dom}(x)`$ is the set of all elements of the sort of $`x`$. It is $`\mathbb N`$ for the number sort and $`\mathcal P(\mathbb N)`$ for the set sort.

```math
\begin{aligned}
\mathrm{Par}(\llcorner \bot \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \bot \lrcorner, \ast) &= [\,], \cr
\mathrm{Par}(\llcorner \mathsf K\,u \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \mathsf K\,u \lrcorner, \ast) &= [u], \cr
\mathrm{Par}(\llcorner \mathsf P(t, u) \lrcorner) &= \{\ast\}, & \mathrm{args}(\llcorner \mathsf P(t, u) \lrcorner, \ast) &= [t, \llcorner \mathsf K\,u \lrcorner], \cr
\mathrm{Par}(\llcorner \forall x \, t(x) \lrcorner) &= \mathrm{Dom}(x), & \mathrm{args}(\llcorner \forall x \, t(x) \lrcorner, p) &= [\llcorner \mathsf K\,t(p) \lrcorner], \cr
\mathrm{Par}(\llcorner a = b \lrcorner) &= \{\ast \mid a \ne b\}, & \mathrm{args}(\llcorner a = b \lrcorner, \ast) &= [\,], \cr
\mathrm{Par}(\llcorner n \in X \lrcorner) &= \emptyset.
\end{aligned}
```

$`\{\ast \mid a \ne b\}`$ is $`\{\ast\}`$ if $`a \ne b`$, and $`\emptyset`$ if $`a = b`$. In rule (1) of section 5.3, a value of type $`t`$ is called with a parameter $`p \in \mathrm{Par}(t)`$ and arguments whose sequence of types is $`\mathrm{args}(t, p)`$.

**Property 2.** For a type $`t`$, $`p \in \mathrm{Par}(t)`$ and an entry $`s`$ of $`\mathrm{args}(t, p)`$, we have $`\mathrm{row}(s) \lt \mathrm{row}(t)`$. For each equation of Definition 3, this reads as follows.

```math
\begin{aligned}
\mathrm{row}(u) &\lt \mathrm{row}(\llcorner \mathsf K\,u \lrcorner), \cr
\mathrm{row}(t) &\lt \mathrm{row}(\llcorner \mathsf P(t, u) \lrcorner), \cr
\mathrm{row}(\llcorner \mathsf K\,u \lrcorner) &\lt \mathrm{row}(\llcorner \mathsf P(t, u) \lrcorner), \cr
\mathrm{row}(\llcorner \mathsf K\,t(p) \lrcorner) &\lt \mathrm{row}(\llcorner \forall x \, t(x) \lrcorner).
\end{aligned}
```

The sequences of argument types of $`\llcorner \bot \lrcorner`$ and $`\llcorner a = b \lrcorner`$ are empty, and $`\llcorner n \in X \lrcorner`$ has no parameter, so there is no inequality for them.

**Proof.** The equations for $`\mathrm{row}`$ in Definition 2 give the following.

```math
\begin{aligned}
\mathrm{row}(\llcorner \mathsf K\,u \lrcorner) &= \mathrm{row}(u) + 1, \cr
\mathrm{row}(\llcorner \mathsf P(t, u) \lrcorner) &= \max(\mathrm{row}(t), \mathrm{row}(u) + 1) + 1 = \max(\mathrm{row}(t), \mathrm{row}(\llcorner \mathsf K\,u \lrcorner)) + 1, \cr
\mathrm{row}(\llcorner \forall x \, t(x) \lrcorner) &= \mathrm{row}(t(p)) + 2 = \mathrm{row}(\llcorner \mathsf K\,t(p) \lrcorner) + 1.
\end{aligned}
```

The first line gives the first inequality, the second line gives the second and third inequalities, and the third line gives the fourth inequality. $`\square`$

**Definition 4 (reading of formulas).** For a formula $`A`$ and an assignment $`\eta`$ of elements to its free variables, we define the type $`[\![A]\!]`$ as follows.

- $`[\![\bot]\!] = \llcorner \bot \lrcorner`$ and $`[\![\top]\!] = \llcorner \mathsf P(\bot, \bot) \lrcorner`$. An atomic formula is sent to the atom whose terms are evaluated by $`\eta`$.
- $`[\![\lnot A]\!] = \llcorner \mathsf P([\![A]\!], \bot) \lrcorner`$ and $`[\![A \to B]\!] = \llcorner \mathsf P([\![A]\!], [\![B]\!]) \lrcorner`$.
- $`[\![A \land B]\!] = \lnot (A \to \lnot B)`$ and $`[\![A \lor B]\!] = \lnot A \to \lnot\lnot B`$, where each right side stands for its reading. $`[\![A \leftrightarrow B]\!]`$ is the reading of the $`\land`$ of the two implications.
- $`[\![\forall x \, A]\!] = \llcorner \forall x \, [\![A]\!] \lrcorner`$ and $`[\![\exists x \, A]\!] = \lnot \forall x \, \lnot A`$, where the right side of the second equation stands for its reading.

$`\llcorner \forall x \, [\![A]\!] \lrcorner`$ assigns the type $`[\![A]\!]`$ to each element $`p`$ of the sort of $`x`$. Here $`[\![A]\!]`$ is read under the assignment that changes only the value of $`x`$ in $`\eta`$ to $`p`$. Every atom has row $`0`$, so by induction on $`A`$, the row of $`[\![A]\!]`$ does not depend on the assignment. Hence the condition of rule 6 of Definition 2 holds.

$`\mathrm{rk}(A) := \mathrm{row}([\![A]\!])`$ is called the **rank** of $`A`$. Atoms have rank 0. We have $`\mathrm{rk}(A \to B) = \mathrm{ar}(\mathrm{rk}\,A, \mathrm{rk}\,B)`$ and $`\mathrm{rk}(\forall x \, A) = \mathrm{rk}(A) + 2`$. The reading commutes with substitution.

**Example 1.** Consider the formula $`A := (0 \in X \to 0 \in X)`$, where a set is assigned to $`X`$. By Definition 4, $`[\![A]\!] = \llcorner \mathsf P(0 \in X, 0 \in X) \lrcorner`$. By Definition 3, $`\mathrm{Par}([\![A]\!]) = \{\ast\}`$ and $`\mathrm{args}([\![A]\!], \ast) = [\llcorner 0 \in X \lrcorner, \llcorner \mathsf K\,(0 \in X) \lrcorner]`$. Its row is $`\mathrm{ar}(0, 0) = 2`$.

**Example 2.** Let $`r := \mathrm{rk}(\varphi)`$. The ranks of the parts of $`\mathrm{Min}(\varphi)`$ are as follows.

| Formula | Rank |
|---|---|
| $`n \in X`$ | $`0`$ |
| $`\lnot\, y \in X`$ | $`2`$ |
| $`\exists n \, (n \in X)`$ | $`5`$ |
| $`\varphi(y, x) \to \lnot\, y \in X`$ | $`\max(r, 3) + 1`$ |
| $`\forall y \, (\varphi(y, x) \to \lnot\, y \in X)`$ | $`\max(r, 3) + 3`$ |
| $`x \in X \land \forall y \, (\cdots)`$ | $`\max(r, 3) + 7`$ |
| $`\exists x \, (\cdots)`$ | $`\max(r, 3) + 11`$ |
| $`\exists n \, (n \in X) \to \exists x \, (\cdots)`$ | $`\max(r, 3) + 13`$ |
| $`\mathrm{Min}(\varphi)`$ | $`\max(r, 3) + 15`$ |

We computed this table by hand from Definition 4. For example, the rank of $`\lnot A`$ is $`\max(\mathrm{rk}\,A, 1) + 1`$, and the rank of $`\exists x \, A`$ is $`\max(\mathrm{rk}\,A, 1) + 4`$.

## 5.3 Programs and values

In this section, we define programs by rules (Definition 5), values as tuples that contain programs (Definition 6), and one step of execution (Definition 7). First we fix some notation.

- We write a finite sequence as $`[s_0, \ldots, s_{j-1}]`$. The empty sequence is $`[\,]`$. We write $`\Gamma \frown \Delta`$ for the sequence $`\Gamma`$ followed by the sequence $`\Delta`$.
- The **variables** of a sequence $`\Gamma = [s_0, \ldots, s_{j-1}]`$ are the indices $`i \lt j`$. Let $`\Gamma(i) := s_i`$. For a sequence of variables $`\vec x = [x_0, \ldots, x_{m-1}]`$, let $`\Gamma(\vec x) := [\Gamma(x_0), \ldots, \Gamma(x_{m-1})]`$.
- For a map $`\Theta`$ that assigns a type $`\Theta(n)`$ of row $`r`$ to each number $`n`$, and a set $`Y`$, we call $`\llcorner \mathsf M(Y, \Theta) \lrcorner`$ a **mark type**. Let $`\mathrm{row}(\llcorner \mathsf M(Y, \Theta) \lrcorner) := r + 2`$ and $`\mathrm{Par}(\llcorner \mathsf M(Y, \Theta) \lrcorner) := \emptyset`$.
- A finite sequence of types and mark types is called a **context**.

**Definition 5 (programs).** We define the relation $`\Gamma \vdash_V Q : d`$ between a natural number $`V`$ (the **row bound**), a context $`\Gamma`$, a natural number $`d`$ (the **depth**) and a **program** $`Q`$ inductively by the rules (1) to (8) below. We read $`\Gamma \vdash_V Q : d`$ as "$`Q`$ is a program with row bound $`V`$, context $`\Gamma`$ and depth $`d`$". Only what these rules build is a program. When $`V`$ is fixed, we write $`\vdash`$ for $`\vdash_V`$.

In each rule, if all premises above the line hold, then the statement below the line holds. A premise followed by $`(p \in S)`$ is required for every $`p`$ in $`S`$. The first word of a program (such as $`\mathtt{call}`$) is called its **command**.

(1) $`\mathtt{call}`$:

```math
\frac{\Gamma(f) = t \qquad \mathrm{row}(t) \le V \qquad p \in \mathrm{Par}(t) \qquad \Gamma(\vec x) = \mathrm{args}(t, p)}{\Gamma \vdash \mathtt{call}\ f\ p\ \vec x : d}
```

(2) $`\mathtt{alloc}`$: Let $`t`$ be a type that is not of the form $`\llcorner n \in X \lrcorner`$, and let $`B = (B_p)_{p \in \mathrm{Par}(t)}`$.

```math
\frac{\mathrm{row}(t) \le V \qquad \Gamma(\vec y) = \Delta \qquad e \le d \qquad \mathrm{args}(t, p) \frown \Delta \vdash B_p : e \ \ (p \in \mathrm{Par}(t)) \qquad \Gamma \frown [t] \vdash Q' : d}{\Gamma \vdash \mathtt{alloc}\ t\ \vec y\ e\ B\ Q' : d + 1}
```

(3) $`\mathtt{allocBatch}`$: Let each $`t_i`$ be a type that is not of the form $`\llcorner n \in X \lrcorner`$, and let $`B_i = (B_{i,p})_{p \in \mathrm{Par}(t_i)}`$. Let $`\Gamma_0 := \Gamma`$ and $`\Gamma_{i+1} := \Gamma_i \frown [t_i]`$.

```math
\frac{\begin{gathered} g \le d \qquad \Gamma_n \vdash Q' : g \qquad \mathrm{row}(t_i) \le V \ \ (i \lt n) \qquad \Gamma_i(\vec y_i) = \Delta_i \ \ (i \lt n) \cr e_i \le g \ \ (i \lt n) \qquad \mathrm{args}(t_i, p) \frown \Delta_i \vdash B_{i,p} : e_i \ \ (i \lt n,\ p \in \mathrm{Par}(t_i)) \end{gathered}}{\Gamma \vdash \mathtt{allocBatch}\ (t_i, \vec y_i, e_i, B_i)_{i \lt n}\ g\ Q' : d + 1}
```

(4) $`\mathtt{fresh}`$: Let $`\Theta`$ be a map that assigns a type of row $`r`$ to each number.

```math
\frac{r + 2 \le V \qquad \Gamma \frown [\llcorner \mathsf M(Y, \Theta) \lrcorner] \vdash Q'_Y : d \ \ (Y \subseteq \mathbb N)}{\Gamma \vdash \mathtt{fresh}\ r\ \Theta\ (Q'_Y)_Y : d + 1}
```

(5) $`\mathtt{pack}`$ and (6) $`\mathtt{unpack}`$: $`r`$ is the row of the types of $`\Theta`$.

```math
\frac{r + 2 \le V \qquad \Gamma(m) = \llcorner \mathsf M(Y, \Theta) \lrcorner \qquad \Gamma(v) = \Theta(n) \qquad \Gamma \frown [\llcorner n \in Y \lrcorner] \vdash Q' : d}{\Gamma \vdash \mathtt{pack}\ n\ m\ v\ Q' : d + 1}
```

```math
\frac{r + 2 \le V \qquad \Gamma(m) = \llcorner \mathsf M(Y, \Theta) \lrcorner \qquad \Gamma(\mathit{tok}) = \llcorner n \in Y \lrcorner \qquad \Gamma(k) = \llcorner \mathsf K\,\Theta(n) \lrcorner}{\Gamma \vdash \mathtt{unpack}\ n\ m\ \mathit{tok}\ k : d}
```

(7) $`\mathtt{first}`$ and (8) $`\mathtt{next}`$: $`R`$ is a relation on $`\mathbb N`$.

```math
\frac{\Gamma \frown [\llcorner y \in Y \lrcorner] \vdash Q'_y : d \ \ (y \in \mathbb N)}{\Gamma \vdash \mathtt{first}\ Y\ (Q'_y)_y : d + 1}
```

```math
\frac{\Gamma(\mathit{tok}) = \llcorner x \in Y \lrcorner \qquad \Gamma \frown [\llcorner y \in Y \lrcorner] \vdash Q'_y : d \ \ (y \in \mathbb N,\ R(y, x))}{\Gamma \vdash \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y : d + 1}
```

**Definition 6 (values).** We define a **value** of a type or mark type $`s`$ inductively as a tuple of the following form that satisfies the conditions below.

```math
(\Delta, \vec w, g, B), \qquad B = (B_p)_{p \in \mathrm{Par}(s)}
```

- $`\Delta`$ is a context, and $`\vec w = [w_0, \ldots, w_{j-1}]`$ is a sequence in which each $`w_i`$ is a value of $`\Delta(i)`$. We call $`\vec w`$ the **captured values**.
- $`g`$ is a natural number. We call $`g`$ the **saved depth**.
- For each $`p \in \mathrm{Par}(s)`$, we have $`\mathrm{args}(s, p) \frown \Delta \vdash B_p : g`$. We call $`B_p`$ a **body**.

A value of a type $`\llcorner n \in X \lrcorner`$ is called a **token**, a value of a mark type is called a **mark**, and a value of a type $`\llcorner \mathsf K\,t \lrcorner`$ is called a **continuation** of $`t`$. For tokens and marks, $`\mathrm{Par}(s) = \emptyset`$, so $`B`$ is the empty family $`\emptyset`$. The tuple $`\mathbf 0 := ([\,], [\,], 0, \emptyset)`$ is a value of every type $`\llcorner n \in X \lrcorner`$ and every mark type.

**Definition 7 (configurations and steps).** A **configuration** is a pair $`\langle Q, \varepsilon \rangle`$, where $`\Gamma \vdash Q : d`$ for some context $`\Gamma`$ and some $`d`$, and $`\varepsilon = [\varepsilon_0, \ldots, \varepsilon_{j-1}]`$ is a sequence in which each $`\varepsilon_i`$ is a value of $`\Gamma(i)`$. We call $`\Gamma`$ the context of the configuration. For a sequence of variables $`\vec x`$, let $`\varepsilon(\vec x) := [\varepsilon_{x_0}, \ldots, \varepsilon_{x_{m-1}}]`$. We define the relation $`\to`$ (one **step**) between configurations for each command as follows.

```math
\begin{aligned}
\langle \mathtt{call}\ f\ p\ \vec x, \varepsilon \rangle &\to \langle B_p, \varepsilon(\vec x) \frown \vec w \rangle && (\varepsilon_f = (\Delta, \vec w, g, B)), \cr
\langle \mathtt{alloc}\ t\ \vec y\ e\ B\ Q', \varepsilon \rangle &\to \langle Q', \varepsilon \frown [(\Gamma(\vec y), \varepsilon(\vec y), e, B)] \rangle, \cr
\langle \mathtt{allocBatch}\ (t_i, \vec y_i, e_i, B_i)_{i \lt n}\ g\ Q', \varepsilon \rangle &\to \langle Q', \varepsilon^{(n)} \rangle && (\varepsilon^{(0)} := \varepsilon,\ \varepsilon^{(i+1)} := \varepsilon^{(i)} \frown [(\Gamma_i(\vec y_i), \varepsilon^{(i)}(\vec y_i), e_i, B_i)]), \cr
\langle \mathtt{fresh}\ r\ \Theta\ (Q'_Y)_Y, \varepsilon \rangle &\to \langle Q'_Y, \varepsilon \frown [\mathbf 0] \rangle && (Y \subseteq \mathbb N), \cr
\langle \mathtt{pack}\ n\ m\ v\ Q', \varepsilon \rangle &\to \langle Q', \varepsilon \frown [([\Gamma(m), \Gamma(v)], [\varepsilon_m, \varepsilon_v], 0, \emptyset)] \rangle, \cr
\langle \mathtt{unpack}\ n\ m\ \mathit{tok}\ k, \varepsilon \rangle &\to \langle B_\ast, [w'_1] \frown \vec w \rangle && (\varepsilon_{\mathit{tok}} = ([\Gamma(m), \Theta(n)], [w'_0, w'_1], g', \emptyset),\ \varepsilon_k = (\Delta, \vec w, g, B)), \cr
\langle \mathtt{first}\ Y\ (Q'_y)_y, \varepsilon \rangle &\to \langle Q'_y, \varepsilon \frown [\mathbf 0] \rangle && (y \in \mathbb N), \cr
\langle \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y, \varepsilon \rangle &\to \langle Q'_y, \varepsilon \frown [\mathbf 0] \rangle && (y \in \mathbb N,\ R(y, x)).
\end{aligned}
```

The parentheses on the right are the conditions for the step. $`\Gamma`$ is the context of the configuration, and $`\Gamma_i`$ is as in rule (3). For $`\mathtt{fresh}`$ there is one step for each set $`Y`$, and for $`\mathtt{first}`$ and $`\mathtt{next}`$ there is one step for each $`y`$ that satisfies the condition. What chooses $`y`$ for $`\mathtt{first}`$ and $`\mathtt{next}`$ is called the **oracle**, and $`y`$ is called the **answer** of the oracle. The machine of chapter 6 chooses a name that has not been used yet as $`Y`$ for $`\mathtt{fresh}`$.

**Property 3.**

1. If $`\langle Q, \varepsilon \rangle`$ is a configuration and $`\langle Q, \varepsilon \rangle \to \langle Q', \varepsilon' \rangle`$, then $`\langle Q', \varepsilon' \rangle`$ is a configuration.
2. Rules (1) and (6) have no premise for a continuing program. Hence, after a step of $`\mathtt{call}`$ or $`\mathtt{unpack}`$, the program of the configuration is the body of the called value. The rest of the calling program remains nowhere.
3. A configuration $`\langle Q, \varepsilon \rangle`$ has no step only in the following two cases.
   - $`Q = \mathtt{next}\ R\ x\ \mathit{tok}\ (Q'_y)_y`$, and no $`y`$ satisfies $`R(y, x)`$.
   - $`Q = \mathtt{unpack}\ n\ m\ \mathit{tok}\ k`$, and $`\varepsilon_{\mathit{tok}}`$ is not of the form $`([\Gamma(m), \Theta(n)], [w'_0, w'_1], g', \emptyset)`$ made by $`\mathtt{pack}`$.
4. If $`\Gamma \vdash Q : d`$, then in a sequence of steps from $`\langle Q, \varepsilon \rangle`$, at most $`d`$ steps of other commands come before the first step of $`\mathtt{call}`$ or $`\mathtt{unpack}`$.

**Proof.** For 1, we check each command. For example, for $`\mathtt{call}`$, $`\varepsilon_f = (\Delta, \vec w, g, B)`$ is a value of $`t = \Gamma(f)`$, so $`\mathrm{args}(t, p) \frown \Delta \vdash B_p : g`$. Each entry of $`\varepsilon(\vec x) \frown \vec w`$ is a value of the corresponding entry of $`\Gamma(\vec x) \frown \Delta = \mathrm{args}(t, p) \frown \Delta`$. The other commands are similar. 2 follows from Definitions 5 and 7. For 3, we look at the parentheses on the right of Definition 7. The condition for $`\mathtt{call}`$ always holds, since $`\varepsilon_f`$ is a value of $`\Gamma(f)`$. The same holds for $`\varepsilon_k`$ in $`\mathtt{unpack}`$. There is always a $`Y`$ or a $`y`$ that satisfies the condition for $`\mathtt{fresh}`$ or $`\mathtt{first}`$. For 4, in rules (2) to (5), (7) and (8), the depth below the line is $`d + 1`$, and the depth of the continuing program is at most $`d`$. Since depths are natural numbers, at most $`d`$ steps of other commands come in a row. $`\square`$

By item 2 of Property 3, a value does not return an answer to its caller. It passes the answer by calling a continuation that it received as an argument. For example, the body $`B_\ast`$ of a value of type $`\llcorner \mathsf P(t, u) \lrcorner`$ is a program with context $`[t, \llcorner \mathsf K\,u \lrcorner] \frown \Delta`$. When $`B_\ast`$ has made a value of $`u`$ in a variable $`x`$, it passes the value to the continuation in variable $`1`$ by $`\mathtt{call}\ 1\ \ast\ [x]`$. This style of writing is called **continuation-passing style** (CPS).

**Example 3.** We make one value of the type $`t := \llcorner \mathsf P(0 \in X, 0 \in X) \lrcorner`$ of Example 1. Let $`V \ge 1`$. By Example 1, $`\mathrm{Par}(t) = \{\ast\}`$ and $`\mathrm{args}(t, \ast) = [\llcorner 0 \in X \lrcorner, \llcorner \mathsf K\,(0 \in X) \lrcorner]`$.

```math
\mathit{id} := ([\,], [\,], 0, B), \qquad B_\ast := \mathtt{call}\ 1\ \ast\ [0]
```

Let $`\Gamma := \mathrm{args}(t, \ast) \frown [\,]`$ and $`u := \llcorner \mathsf K\,(0 \in X) \lrcorner`$. Then the following hold.

```math
\Gamma(1) = u, \qquad \mathrm{row}(u) = 1 \le V, \qquad \ast \in \mathrm{Par}(u), \qquad \Gamma([0]) = [\llcorner 0 \in X \lrcorner] = \mathrm{args}(u, \ast)
```

Hence $`\Gamma \vdash B_\ast : 0`$ by rule (1), and $`\mathit{id}`$ is a value of $`t`$. When it is called with a token $`z`$ and a continuation $`\kappa = (\Delta, \vec w, g, C)`$, it proceeds as follows by Definition 7.

```math
\langle B_\ast, [z, \kappa] \rangle \to \langle C_\ast, [z] \frown \vec w \rangle
```

That is, $`\mathit{id}`$ passes the token $`z`$ unchanged to $`\kappa`$. $`\mathit{id}`$ is evidence for $`0 \in X \to 0 \in X`$. We checked this by hand from Definitions 5 to 7.

## 5.4 Compiling derivations

**Definition 8 (producers).** A **producer** of a formula $`A`$ is a pair of a natural number $`N`$ and the following family of programs. For each $`V, d \ge N`$, each assignment $`\eta`$ to the free variables, each context $`\Gamma`$, and each variable $`k`$ with $`\Gamma(k) = \llcorner \mathsf K\,[\![A]\!] \lrcorner`$, there is a program $`Q`$ with $`\Gamma \vdash_V Q : d`$. $`Q`$ passes a value of $`[\![A]\!]`$ to $`k`$. It may, however, call other values on the way. $`N`$ is called the **upper bound** of the producer.

**Theorem 1 (compilation).** From a derivation $`D : \mathrm{Z}_2 \vdash \sigma`$ that does not use extensionality, one can build a producer $`\mathrm{comp}(D)`$ of $`\sigma`$. Its upper bound is determined by recursion on the tree of $`D`$.

**Proof sketch.** We build a producer for each rule of derivations.

- **Modus ponens**: From a producer $`x`$ of $`A`$ and a producer $`f`$ of $`A \to B`$, we build a producer of $`B`$. Let $`\Gamma(k) = \llcorner \mathsf K\,[\![B]\!] \lrcorner`$. With $`\mathtt{alloc}`$, we create a continuation $`\kappa`$ that receives a value $`g`$ of $`[\![A \to B]\!]`$. The body of $`\kappa`$ creates a continuation $`\kappa'`$ that receives a value $`u`$ of $`[\![A]\!]`$ and performs $`\mathtt{call}\ g\ \ast\ [u, k]`$. Then the body runs the program of $`x`$ with $`\kappa'`$. Finally, we run the program of $`f`$ with $`\kappa`$. The upper bound is the sum of the upper bounds of $`x`$ and $`f`$ and $`\mathrm{rk}(A) + \mathrm{rk}(A \to B) + 4`$.
- **Generalization**: We create a value of $`\llcorner \forall x \, [\![A]\!] \lrcorner`$. When its body receives an element $`x`$, it runs the program of the premise with the assignment of $`x`$.
- **Substitution, strengthening**: The upper bound does not change. In strengthening, we assign one element of the domain to the variable that is removed.
- **Logical axioms**: The propositional axioms are given by fixed program templates. For example, for $`(\lnot A \to A) \to A`$, the program creates a value $`e : [\![\lnot A]\!]`$ that captures the current continuation. When $`e`$ receives a value $`u`$ of $`A`$, it discards its own continuation and passes $`u`$ to the captured continuation. The quantifier axioms and the equality axioms are also given by templates. For the substitution axiom of equality, we split cases in the metatheory by whether $`x = y`$.
- **Arithmetic axioms**: For a type $`t`$ that contains no set, we build by recursion on the construction of $`t`$ a program that creates a value of $`t`$ if $`t`$ is true, and a program that receives a value of $`t`$ and discards it if it is false. The upper bound is $`3\,\mathrm{row}(t) + 2`$. The arithmetic axioms are true in $`\mathbb N`$, so we use the first program.
- **Induction**: We create a value of $`\forall X \, ((0 \in X \land \forall i \, (i \in X \to i+1 \in X)) \to \forall n \, n \in X)`$. The body at an element $`n`$ creates $`n`$ continuations $`\kappa_0, \ldots, \kappa_{n-1}`$ with one $`\mathtt{allocBatch}`$. $`\kappa_i`$ receives a token of $`\llcorner i \in X \lrcorner`$. It uses the induction step and passes a token of $`\llcorner i+1 \in X \lrcorner`$ to $`\kappa_{i+1}`$. $`\kappa_n`$ is the given continuation. The depth is 2, independently of $`n`$.
- **Comprehension**: We create a value of $`\exists X \, \forall n \, (n \in X \leftrightarrow \psi(n))`$. Let $`\Theta(n) := [\![\psi(n)]\!]`$ and $`r := \mathrm{rk}(\psi)`$. With $`\mathtt{fresh}\ r\ \Theta`$, we create a name $`Y`$ and a mark $`m`$. $`n \in Y \to \psi(n)`$ is given by $`\mathtt{unpack}`$, and $`\psi(n) \to n \in Y`$ is given by $`\mathtt{pack}`$. The parameters are closed by generalization. $`\square`$

**[Explanation]** The reading $`[\![\cdot]\!]`$ is a double-negation translation. The axioms of classical logic are realized by capturing continuations. The only evidence that something is an element of a name $`Y`$ is a token. Tokens cannot be called. Extensionality is removed because a value of extensionality would have to produce a value of $`\llcorner \bot \lrcorner`$ from evidence that consists of tokens.

## 5.5 The challenger

Let $`R`$ be a relation on $`\mathbb N`$ that satisfies $`R(y, x) \Rightarrow \mathbb N_2 \models \varphi(y, x)`$. In chapter 6 we take $`R := \prec_\varphi`$.

**Definition 9 (the challenger).** Reserve one name $`P`$. The **challenger** is a continuation that receives a value $`\mu`$ of $`[\![\mathrm{Min}(\varphi)]\!]`$ and does the following.

1. It specializes $`\mu`$ at $`X = P`$.
2. With $`\mathtt{first}\ P`$, it receives $`x_0`$ and a token of $`\llcorner x_0 \in P \lrcorner`$ from the oracle. With these it builds a value of $`\exists n \, (n \in P)`$ and passes it to $`\mu`$.
3. The proof sends back, for some $`x`$, a pair of a token of $`\llcorner x \in P \lrcorner`$ and a value $`\nu`$ of "$`x`$ is minimal". With $`\mathtt{next}\ R\ x`$, the challenger receives $`y`$ (with $`R(y, x)`$) and a token of $`\llcorner y \in P \lrcorner`$ from the oracle.
4. By $`R(y, x)`$, $`\varphi(y, x)`$ is true. It builds a value of $`[\![\varphi(y, x)]\!]`$ by the same method as for the arithmetic axioms. It specializes $`\nu`$ at $`y`$ and applies the result to that value, and it obtains a value of $`\lnot\, y \in P`$. It applies this value to the token of $`\llcorner y \in P \lrcorner`$ and reaches a value of $`\llcorner \bot \lrcorner`$.

**Definition 10 (the row bound).**

```math
V := N(\mathrm{comp}(D)) + 3\,\mathrm{rk}(\varphi) + 2 + \mathrm{rk}(\varphi) + 64
```

We run the program of the producer $`\mathrm{comp}(D)`$ with the challenger as the continuation and with depth $`V`$. We combine this into one program $`c_D`$ with $`[\,] \vdash_V c_D : V + 1`$.

$`V`$ is determined by $`D`$ and $`\varphi`$ alone. It does not depend on the oracle's answers.

In a sequence of steps from $`c_D`$, the second case of item 3 of Property 3 does not occur. $`c_D`$ uses $`\mathtt{first}`$ and $`\mathtt{next}`$ only for the name $`P`$. The machine of chapter 6 chooses a new name other than $`P`$ as $`Y`$ for $`\mathtt{fresh}`$. Hence every token of a name $`Y`$ that has a variable of a mark type $`\llcorner \mathsf M(Y, \Theta) \lrcorner`$ is made by $`\mathtt{pack}`$.

To keep answering the challenger's $`\mathtt{next}`$ is to keep claiming that $`P`$ is an infinite descending sequence of $`R`$. The proof of $`\mathrm{Min}(\varphi)`$ eventually claims a minimal element. Each time it does so, the challenger asks for a smaller element. In chapter 6 we show that this execution is accompanied by a descent of BM4 arrays.

## Use in this repository

| Used in | Terms used |
|---|---|
| [6 BM4 lower bound 2](06-bm4-lower-machine.md) | type, row, Property 2, program, value, command, depth, token, mark, oracle, challenger, $`V`$, $`c_D`$ |
| README "Shape of the proof" | continuation-passing style, Theorem 1, Definition 9 |
