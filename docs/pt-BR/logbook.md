# Diário de bordo

Registro dos passos na ordem em que aconteceram: o que se tentou, o que funcionou, o que estava errado e quem ou o que pegou o erro. Serve de base para contar a história depois.

## 30 de dezembro de 2026

### De onde veio a ideia
A pergunta era se o Lean serviria para roteamento, e a primeira candidata foi a pesquisa HRA. A conferência mostrou que as afirmações dela não se sustentavam nos próprios experimentos, então não havia o que provar. O problema interplanetário tinha teoremas escritos no papel, e virou o alvo, começando pelas variantes mais simples.

### Passo 1. MTZ
O primeiro teorema: as restrições de Miller, Tucker e Zemlin proíbem os ciclos soltos e nada além disso. Levou várias tentativas de compilação, quase todas por detalhes de notação.

### Passo 2. A volta dos arcos para as rotas
Arcos com no máximo um antecessor e um sucessor por cliente, sem ciclo, formam rotas. A prova acrescenta os clientes em uma ordem em que cada um vem depois do seu antecessor. Compilou na primeira tentativa.

### Passo 3. O modelo com cargas
O modelo inteiro e as rotas viáveis se equivalem quando as demandas são positivas. Com demanda zero o modelo aceita um ciclo, e o contraexemplo virou teste.

### Passo 4. Janelas de tempo
Basta testar a saída mais cedo. Depois se descobriu que esse fato, e o MTZ para uma rota, já estavam em outros repositórios Lean. Uma busca anterior, mais rápida, tinha dito que não.

### Passo 5. A forma das soluções da relaxação
Previsto como a maior parte, saiu rápido: a prova do passo 2 foi reaproveitada, com as visitas no papel dos clientes.

O erro que o Lean não pegou: a definição de caminho não proibia uma viagem direta do depósito ao depósito, embora o texto dissesse que os pares usados eram só os do caminho. As provas passavam. A leitura do enunciado é que achou.

### Passo 6. Validade e refinamento
Toda viagem real aparece na relaxação com custo igual ou menor. Com células menores, o ótimo da relaxação não diminui. O texto dizia primeiro que "a cota nunca piora", o que é falso para um solver interrompido antes do fim.

### Passo 7. O piso de Hohmann
Entre duas órbitas circulares, cada queima de qualquer arco é pelo menos a da transferência de Hohmann, seja qual for o plano, a forma ou a duração. A prova usa só a conservação da energia e do momento angular, que entra como descrição do arco. O exemplo do teste usa raios 1 e 49, porque aí todas as velocidades são frações.
