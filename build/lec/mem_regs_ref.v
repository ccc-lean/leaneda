module mem_regs_ref (
  input wire clk,
  input wire rst,
  input wire [2-1:0] addr,
  input wire [8-1:0] wdata,
  input wire [1-1:0] we,
  output wire [8-1:0] rdata
);
  reg [8-1:0] mem_0;
  always @(posedge clk) begin
    if (rst) mem_0 <= 8'd0;
    else if (w__7) mem_0 <= wdata;
  end
  reg [8-1:0] mem_1;
  always @(posedge clk) begin
    if (rst) mem_1 <= 8'd0;
    else if (w__9) mem_1 <= wdata;
  end
  reg [8-1:0] mem_2;
  always @(posedge clk) begin
    if (rst) mem_2 <= 8'd0;
    else if (w__11) mem_2 <= wdata;
  end
  reg [8-1:0] mem_3;
  always @(posedge clk) begin
    if (rst) mem_3 <= 8'd0;
    else if (w__13) mem_3 <= wdata;
  end
  wire [1-1:0] w__0;
  assign w__0 = addr == 2'd3;
  wire [1-1:0] w__1;
  assign w__1 = addr == 2'd2;
  wire [1-1:0] w__2;
  assign w__2 = addr == 2'd1;
  wire [8-1:0] w__3;
  assign w__3 = w__2 ? mem_1 : mem_0;
  wire [8-1:0] w__4;
  assign w__4 = w__1 ? mem_2 : w__3;
  wire [8-1:0] w__5;
  assign w__5 = w__0 ? mem_3 : w__4;
  assign rdata = w__5;
  wire [1-1:0] w__6;
  assign w__6 = addr == 2'd0;
  wire [1-1:0] w__7;
  assign w__7 = we & w__6;
  wire [1-1:0] w__8;
  assign w__8 = addr == 2'd1;
  wire [1-1:0] w__9;
  assign w__9 = we & w__8;
  wire [1-1:0] w__10;
  assign w__10 = addr == 2'd2;
  wire [1-1:0] w__11;
  assign w__11 = we & w__10;
  wire [1-1:0] w__12;
  assign w__12 = addr == 2'd3;
  wire [1-1:0] w__13;
  assign w__13 = we & w__12;
endmodule
