module pipe_n3_ref (
  input wire clk,
  input wire rst,
  input wire [1-1:0] in_valid,
  input wire [8-1:0] in_d,
  output wire [1-1:0] out_valid,
  output wire [8-1:0] out_d
);
  reg [1-1:0] pv0;
  always @(posedge clk) begin
    if (rst) pv0 <= 1'd0;
    else if (1'b1) pv0 <= in_valid;
  end
  reg [1-1:0] pv1;
  always @(posedge clk) begin
    if (rst) pv1 <= 1'd0;
    else if (1'b1) pv1 <= pv0;
  end
  reg [1-1:0] pv2;
  always @(posedge clk) begin
    if (rst) pv2 <= 1'd0;
    else if (1'b1) pv2 <= pv1;
  end
  reg [8-1:0] pd0;
  always @(posedge clk) begin
    if (rst) pd0 <= 8'd0;
    else if (1'b1) pd0 <= in_d;
  end
  reg [8-1:0] pd1;
  always @(posedge clk) begin
    if (rst) pd1 <= 8'd0;
    else if (1'b1) pd1 <= pd0;
  end
  reg [8-1:0] pd2;
  always @(posedge clk) begin
    if (rst) pd2 <= 8'd0;
    else if (1'b1) pd2 <= pd1;
  end
  assign out_valid = pv2;
  assign out_d = pd2;
endmodule
