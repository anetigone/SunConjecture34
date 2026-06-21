# Sun Conjecture 3.4 — Lean formalization

本仓库包含 Sun 猜想 3.4 的 Lean 形式化代码。目标命题描述了一个截断 Legendre 符号矩阵的行列式：对满足相应条件的素数 `p`，矩阵

```text
(x + χ(j - k))
```

的行列式等于

```text
⌊(p - 2) / 3⌋² x。
```

机器可读的命题定义在 `SunFormalization/SunConjecture34/Statement.lean` 中。

## 目录结构

所有 Lean 源文件位于 `SunFormalization/SunConjecture34/`：

- `Statement.lean`：定义矩阵、目标多项式和主命题 `Statement`。
- `BaseCases.lean`：小素数基础情形。
- `Legendre.lean`、`GaussSums.lean`、`RootSums.lean`：Legendre 符号、Gauss 和及单位根求和。
- `Matrices.lean`、`LinearAlgebra.lean`、`PolynomialMatrices.lean`、`Indexing.lean`：矩阵和线性代数基础设施。
- `Chapman.lean`、`Reduction.lean`：Chapman 矩阵及主问题的约化。
- `PfaffianSchur.lean`、`SchurKernel.lean`：Pfaffian 与 Schur 核相关恒等式。
- `VsemirnovProducts.lean`、`VsemirnovScalars.lean`、`VsemirnovFactorization.lean`：Vsemirnov 分解所需的乘积、标量和矩阵分解。
- `Axiomatized.lean`：从一个显式公理推出最终结论的当前入口。

## 当前证明状态

- 源文件中没有 `sorry`。
- `Axiomatized.lean` 声明了一个公理 `block_inverse_data_axiom`，并由此证明 `sun_conjecture_3_4_from_axiom`。
- 因而当前版本是“公理化完成”，尚不是完全无公理的闭合证明。

## 使用方式

代码依赖 Lean 4 与 Mathlib，并采用模块前缀 `SunFormalization.SunConjecture34`。请将本目录放入已配置 Mathlib 的 Lake 项目源码根目录中，然后可在项目根目录运行：

```bash
lake env lean SunFormalization/SunConjecture34/Statement.lean
lake env lean SunFormalization/SunConjecture34/Axiomatized.lean
```

也可以在其他 Lean 文件中导入：

```lean
import SunFormalization.SunConjecture34.Statement
import SunFormalization.SunConjecture34.Axiomatized
```

本仓库当前只包含形式化源码，没有固定 Lean/Mathlib 版本的 `lakefile.toml` 或 `lean-toolchain`；复现编译时应使用与代码兼容的 Mathlib 环境。
